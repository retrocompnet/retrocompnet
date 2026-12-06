package reaper

import (
	"fmt"
	"math"
	"net/netip"
	"strconv"
	"strings"

	"retrocomp.network/pkg/keytable"
)

// AllocationSample holds health telemetry reported by an endpoint for a single
// client overlay IP allocation.
type AllocationSample struct {
	OverlayIP  uint32
	PingsOK    uint64
	PingsTotal uint64
	RxPackets  uint64
}

// EndpointMetrics holds parsed Prometheus/OpenMetrics telemetry scraped from an
// enrolled endpoint's /metrics endpoint.
type EndpointMetrics struct {
	Up           bool
	SyncEpoch    uint64
	PeerCount    int
	LeaseExpired bool
	Allocations  map[uint32]AllocationSample
}

// ParseOpenMetrics parses Prometheus/OpenMetrics text exposition telemetry into
// an EndpointMetrics snapshot. Comments, blank lines, unknown metric families,
// and allocation samples with missing, malformed, or non-client IP labels are
// ignored safely.
func ParseOpenMetrics(body string) (*EndpointMetrics, error) {
	out := &EndpointMetrics{
		Allocations: make(map[uint32]AllocationSample),
	}

	rest := body
	lineNum := 0
	for len(rest) > 0 {
		lineNum++
		var rawLine string
		if idx := strings.IndexByte(rest, '\n'); idx >= 0 {
			rawLine = rest[:idx]
			rest = rest[idx+1:]
		} else {
			rawLine = rest
			rest = ""
		}

		line := strings.TrimSpace(rawLine)
		if line == "" || line[0] == '#' {
			continue
		}

		name, labelsRaw, hasLabels, valToken, ok := splitSampleLine(line)
		if !ok {
			if isKnownMetric(name) {
				return nil, fmt.Errorf("reaper: line %d: malformed sample for %q", lineNum, name)
			}
			continue
		}

		switch name {
		case "rcn_up":
			if hasLabels && strings.TrimSpace(labelsRaw) != "" {
				continue
			}
			v, err := parseBoolMetric(valToken)
			if err != nil {
				return nil, fmt.Errorf("reaper: line %d: parse %s: %w", lineNum, name, err)
			}
			out.Up = v
		case "rcn_sync_epoch":
			if hasLabels && strings.TrimSpace(labelsRaw) != "" {
				continue
			}
			v, err := parseUintMetric(valToken)
			if err != nil {
				return nil, fmt.Errorf("reaper: line %d: parse %s: %w", lineNum, name, err)
			}
			out.SyncEpoch = v
		case "rcn_peer_count":
			if hasLabels && strings.TrimSpace(labelsRaw) != "" {
				continue
			}
			v, err := parseUintMetric(valToken)
			if err != nil {
				return nil, fmt.Errorf("reaper: line %d: parse %s: %w", lineNum, name, err)
			}
			if v > uint64(math.MaxInt) {
				return nil, fmt.Errorf("reaper: line %d: %s value %d overflows int", lineNum, name, v)
			}
			out.PeerCount = int(v)
		case "rcn_lease_expired":
			if hasLabels && strings.TrimSpace(labelsRaw) != "" {
				continue
			}
			v, err := parseBoolMetric(valToken)
			if err != nil {
				return nil, fmt.Errorf("reaper: line %d: parse %s: %w", lineNum, name, err)
			}
			out.LeaseExpired = v
		case "rcn_allocation_pings_ok", "rcn_allocation_pings_total", "rcn_allocation_rx_packets":
			if !hasLabels {
				continue
			}
			ipStr, found := extractLabel(labelsRaw, "ip")
			if !found {
				continue
			}
			ip, valid := parseClientIPv4(ipStr)
			if !valid {
				continue
			}
			v, err := parseUintMetric(valToken)
			if err != nil {
				return nil, fmt.Errorf("reaper: line %d: parse %s for %s: %w", lineNum, name, ipStr, err)
			}
			sample := out.Allocations[ip]
			sample.OverlayIP = ip
			switch name {
			case "rcn_allocation_pings_ok":
				sample.PingsOK = v
			case "rcn_allocation_pings_total":
				sample.PingsTotal = v
			case "rcn_allocation_rx_packets":
				sample.RxPackets = v
			}
			out.Allocations[ip] = sample
		}
	}

	return out, nil
}

func isKnownMetric(name string) bool {
	switch name {
	case "rcn_up",
		"rcn_sync_epoch",
		"rcn_peer_count",
		"rcn_lease_expired",
		"rcn_allocation_pings_ok",
		"rcn_allocation_pings_total",
		"rcn_allocation_rx_packets":
		return true
	default:
		return false
	}
}

// splitSampleLine extracts the metric name, optional raw label body inside
// braces, and the first whitespace-delimited value token from a trimmed line.
func splitSampleLine(line string) (name, labelsRaw string, hasLabels bool, valToken string, ok bool) {
	nameEnd := strings.IndexAny(line, "{ \t")
	if nameEnd <= 0 {
		return line, "", false, "", false
	}
	name = line[:nameEnd]
	rem := strings.TrimLeft(line[nameEnd:], " \t")

	if len(rem) > 0 && rem[0] == '{' {
		hasLabels = true
		closeIdx := findMatchingBrace(rem)
		if closeIdx < 0 {
			return name, "", true, "", false
		}
		labelsRaw = rem[1:closeIdx]
		rem = strings.TrimLeft(rem[closeIdx+1:], " \t")
	}

	if rem == "" {
		return name, labelsRaw, hasLabels, "", false
	}
	if end := strings.IndexAny(rem, " \t"); end >= 0 {
		valToken = rem[:end]
	} else {
		valToken = rem
	}
	if valToken == "" {
		return name, labelsRaw, hasLabels, "", false
	}
	return name, labelsRaw, hasLabels, valToken, true
}

// findMatchingBrace locates the closing '}' for a label list starting at s[0] == '{',
// skipping over quoted label values and backslash escapes.
func findMatchingBrace(s string) int {
	inQuote := false
	escaped := false
	for i := 1; i < len(s); i++ {
		c := s[i]
		if inQuote {
			if escaped {
				escaped = false
				continue
			}
			if c == '\\' {
				escaped = true
				continue
			}
			if c == '"' {
				inQuote = false
			}
			continue
		}
		switch c {
		case '"':
			inQuote = true
		case '}':
			return i
		}
	}
	return -1
}

// extractLabel parses Prometheus key="value" label pairs from raw and returns
// the unescaped value for wantKey if present and the label syntax is valid.
func extractLabel(raw, wantKey string) (string, bool) {
	var result string
	found := false

	i := 0
	n := len(raw)
	for i < n {
		for i < n && (raw[i] == ' ' || raw[i] == '\t') {
			i++
		}
		if i >= n {
			break
		}

		keyStart := i
		for i < n && raw[i] != '=' && raw[i] != ' ' && raw[i] != '\t' && raw[i] != ',' {
			i++
		}
		if i == keyStart {
			return "", false
		}
		key := raw[keyStart:i]

		for i < n && (raw[i] == ' ' || raw[i] == '\t') {
			i++
		}
		if i >= n || raw[i] != '=' {
			return "", false
		}
		i++ // skip '='

		for i < n && (raw[i] == ' ' || raw[i] == '\t') {
			i++
		}
		if i >= n || raw[i] != '"' {
			return "", false
		}
		i++ // skip opening '"'

		var val strings.Builder
		closed := false
		for i < n {
			c := raw[i]
			i++
			if c == '"' {
				closed = true
				break
			}
			if c == '\\' {
				if i >= n {
					return "", false
				}
				esc := raw[i]
				i++
				switch esc {
				case '\\', '"':
					val.WriteByte(esc)
				case 'n':
					val.WriteByte('\n')
				default:
					val.WriteByte('\\')
					val.WriteByte(esc)
				}
				continue
			}
			val.WriteByte(c)
		}
		if !closed {
			return "", false
		}

		if key == wantKey {
			result = val.String()
			found = true
		}

		for i < n && (raw[i] == ' ' || raw[i] == '\t') {
			i++
		}
		if i < n {
			if raw[i] != ',' {
				return "", false
			}
			i++ // skip ','
		}
	}

	return result, found
}

func parseClientIPv4(raw string) (uint32, bool) {
	addr, err := netip.ParseAddr(raw)
	if err != nil || !addr.Is4() {
		return 0, false
	}
	b := addr.As4()
	ip := keytable.IPv4(b[0], b[1], b[2], b[3])
	if !keytable.IsClientIP(ip) {
		return 0, false
	}
	return ip, true
}

func parseUintMetric(raw string) (uint64, error) {
	if strings.ContainsRune(raw, '_') {
		return 0, fmt.Errorf("invalid numeric value %q", raw)
	}
	if u, err := strconv.ParseUint(raw, 10, 64); err == nil {
		return u, nil
	}
	f, err := strconv.ParseFloat(raw, 64)
	if err != nil {
		return 0, fmt.Errorf("invalid numeric value %q", raw)
	}
	if math.IsNaN(f) || math.IsInf(f, 0) || f < 0 || f >= math.Exp2(64) {
		return 0, fmt.Errorf("numeric value %q out of uint64 range", raw)
	}
	return uint64(f), nil
}

func parseBoolMetric(raw string) (bool, error) {
	if strings.ContainsRune(raw, '_') {
		return false, fmt.Errorf("invalid boolean gauge value %q", raw)
	}
	if u, err := strconv.ParseUint(raw, 10, 64); err == nil {
		return u != 0, nil
	}
	f, err := strconv.ParseFloat(raw, 64)
	if err != nil {
		return false, fmt.Errorf("invalid boolean gauge value %q", raw)
	}
	if math.IsNaN(f) || math.IsInf(f, 0) || f < 0 {
		return false, fmt.Errorf("invalid boolean gauge value %q", raw)
	}
	return f != 0, nil
}
