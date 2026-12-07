// Package dns implements a pure-Go RFC 1035 DNS wire codec, authoritative
// zone store, split-horizon delegating/forwarding UDP server, and UDP client
// for Retrocomp Network (RCN) internal name resolution.
package dns

import (
	"encoding/binary"
	"errors"
	"fmt"
	"strings"
)

// RFC 1035 DNS protocol constants.
const (
	HeaderSize     = 12
	MaxLabelLen    = 63
	MaxNameWireLen = 255

	TypeA     uint16 = 1
	TypeNS    uint16 = 2
	TypeCNAME uint16 = 5
	TypeSOA   uint16 = 6
	TypePTR   uint16 = 12
	TypeMX    uint16 = 15
	TypeTXT   uint16 = 16
	TypeAAAA  uint16 = 28
	TypeDNAME uint16 = 39
	TypeANY   uint16 = 255

	ClassIN  uint16 = 1
	ClassANY uint16 = 255

	RcodeNoError  uint8 = 0
	RcodeFormErr  uint8 = 1
	RcodeServFail uint8 = 2
	RcodeNXDomain uint8 = 3
	RcodeNotImp   uint8 = 4
	RcodeRefused  uint8 = 5
)

const (
	maxPointerHops = 16
	minQuestionLen = 5
	minRecordLen   = 11
)

// Sentinel errors returned by DNS wire encoding and decoding functions.
var (
	ErrNilMessage       = errors.New("dns: message is nil")
	ErrShortPacket      = errors.New("dns: packet shorter than 12-byte header")
	ErrTruncatedMessage = errors.New("dns: message truncated")
	ErrInvalidName      = errors.New("dns: invalid domain name")
	ErrInvalidLabel     = errors.New("dns: invalid label encoding")
	ErrPointerLoop      = errors.New("dns: invalid or cyclic compression pointer")
	ErrInvalidHeader    = errors.New("dns: invalid header field")
	ErrRecordTooLarge   = errors.New("dns: record RDATA exceeds 65535 bytes")
)

// Header represents the 12-byte RFC 1035 Section 4.1.1 DNS message header.
type Header struct {
	ID                 uint16
	Response           bool
	Opcode             uint8
	Authoritative      bool
	Truncated          bool
	RecursionDesired   bool
	RecursionAvailable bool
	Rcode              uint8
}

// Question represents an RFC 1035 Section 4.1.2 DNS question entry.
type Question struct {
	Name  string
	Type  uint16
	Class uint16
}

// Record represents an RFC 1035 Section 4.1.3 DNS resource record.
type Record struct {
	Name  string
	Type  uint16
	Class uint16
	TTL   uint32
	RData []byte
}

// Message represents a complete RFC 1035 DNS message.
type Message struct {
	Header      Header
	Questions   []Question
	Answers     []Record
	Authorities []Record
	Additionals []Record
}

// NormalizeName canonicalizes a domain name to lowercase with a trailing dot
// and enforces RFC 1035 label (<= 63 bytes) and total wire length (<= 255 bytes)
// limits. It returns "" if name is empty or invalid.
func NormalizeName(name string) string {
	if name == "" {
		return ""
	}
	if name == "." {
		return "."
	}

	trimmed := name
	if strings.HasSuffix(trimmed, ".") {
		trimmed = trimmed[:len(trimmed)-1]
	}
	if trimmed == "" {
		return ""
	}

	var b strings.Builder
	b.Grow(len(trimmed) + 1)

	wireLen := 1 // Final root 0x00 octet.
	labelStart := 0
	for i := 0; i <= len(trimmed); i++ {
		if i < len(trimmed) && trimmed[i] != '.' {
			continue
		}
		labelLen := i - labelStart
		if labelLen == 0 || labelLen > MaxLabelLen {
			return ""
		}
		wireLen += 1 + labelLen
		if wireLen > MaxNameWireLen {
			return ""
		}
		for j := labelStart; j < i; j++ {
			c := trimmed[j]
			if c == 0 {
				return ""
			}
			if c >= 'A' && c <= 'Z' {
				c += 'a' - 'A'
			}
			b.WriteByte(c)
		}
		b.WriteByte('.')
		labelStart = i + 1
	}
	return b.String()
}

// ARecord constructs an IN A resource record for a big-endian uint32 IPv4 address.
func ARecord(name string, ttl uint32, ip uint32) Record {
	var rdata [4]byte
	binary.BigEndian.PutUint32(rdata[:], ip)
	return Record{
		Name:  normalizeOrKeep(name),
		Type:  TypeA,
		Class: ClassIN,
		TTL:   ttl,
		RData: rdata[:],
	}
}

// NSRecord constructs an IN NS resource record with wire-encoded host RDATA.
func NSRecord(name string, ttl uint32, host string) Record {
	rdata, err := encodeName(nil, normalizeOrKeep(host))
	if err != nil {
		rdata = nil
	}
	return Record{
		Name:  normalizeOrKeep(name),
		Type:  TypeNS,
		Class: ClassIN,
		TTL:   ttl,
		RData: rdata,
	}
}

// PTRRecord constructs an IN PTR resource record with wire-encoded host RDATA.
func PTRRecord(name string, ttl uint32, host string) Record {
	rdata, err := encodeName(nil, normalizeOrKeep(host))
	if err != nil {
		rdata = nil
	}
	return Record{
		Name:  normalizeOrKeep(name),
		Type:  TypePTR,
		Class: ClassIN,
		TTL:   ttl,
		RData: rdata,
	}
}

// TXTRecord constructs an IN TXT resource record encoded as one or more
// RFC 1035 <character-string> chunks (each up to 255 bytes).
func TXTRecord(name string, ttl uint32, text string) Record {
	var rdata []byte
	if len(text) == 0 {
		rdata = []byte{0}
	} else {
		rdata = make([]byte, 0, len(text)+(len(text)/255)+1)
		for len(text) > 0 {
			n := len(text)
			if n > 255 {
				n = 255
			}
			rdata = append(rdata, byte(n))
			rdata = append(rdata, text[:n]...)
			text = text[n:]
		}
	}
	return Record{
		Name:  normalizeOrKeep(name),
		Type:  TypeTXT,
		Class: ClassIN,
		TTL:   ttl,
		RData: rdata,
	}
}

func normalizeOrKeep(name string) string {
	if norm := NormalizeName(name); norm != "" {
		return norm
	}
	return name
}

// EncodeMessage serializes m into RFC 1035 DNS wire format.
func EncodeMessage(m *Message) ([]byte, error) {
	if m == nil {
		return nil, ErrNilMessage
	}
	if m.Header.Opcode > 0x0F {
		return nil, fmt.Errorf("%w: opcode %d exceeds 4 bits", ErrInvalidHeader, m.Header.Opcode)
	}
	if m.Header.Rcode > 0x0F {
		return nil, fmt.Errorf("%w: rcode %d exceeds 4 bits", ErrInvalidHeader, m.Header.Rcode)
	}
	if len(m.Questions) > 0xFFFF || len(m.Answers) > 0xFFFF || len(m.Authorities) > 0xFFFF || len(m.Additionals) > 0xFFFF {
		return nil, fmt.Errorf("%w: section count exceeds uint16", ErrInvalidHeader)
	}

	buf := make([]byte, HeaderSize, 128)
	binary.BigEndian.PutUint16(buf[0:2], m.Header.ID)

	var flags uint16
	if m.Header.Response {
		flags |= 1 << 15
	}
	flags |= uint16(m.Header.Opcode&0x0F) << 11
	if m.Header.Authoritative {
		flags |= 1 << 10
	}
	if m.Header.Truncated {
		flags |= 1 << 9
	}
	if m.Header.RecursionDesired {
		flags |= 1 << 8
	}
	if m.Header.RecursionAvailable {
		flags |= 1 << 7
	}
	flags |= uint16(m.Header.Rcode & 0x0F)

	binary.BigEndian.PutUint16(buf[2:4], flags)
	binary.BigEndian.PutUint16(buf[4:6], uint16(len(m.Questions)))
	binary.BigEndian.PutUint16(buf[6:8], uint16(len(m.Answers)))
	binary.BigEndian.PutUint16(buf[8:10], uint16(len(m.Authorities)))
	binary.BigEndian.PutUint16(buf[10:12], uint16(len(m.Additionals)))

	var err error
	for _, q := range m.Questions {
		buf, err = encodeName(buf, q.Name)
		if err != nil {
			return nil, fmt.Errorf("encode question %q: %w", q.Name, err)
		}
		buf = binary.BigEndian.AppendUint16(buf, q.Type)
		buf = binary.BigEndian.AppendUint16(buf, q.Class)
	}

	for _, section := range [][]Record{m.Answers, m.Authorities, m.Additionals} {
		for _, rec := range section {
			buf, err = encodeRecord(buf, rec)
			if err != nil {
				return nil, err
			}
		}
	}
	return buf, nil
}

func encodeRecord(dst []byte, rec Record) ([]byte, error) {
	if len(rec.RData) > 0xFFFF {
		return nil, fmt.Errorf("%w: %d bytes for %q", ErrRecordTooLarge, len(rec.RData), rec.Name)
	}
	var err error
	dst, err = encodeName(dst, rec.Name)
	if err != nil {
		return nil, fmt.Errorf("encode record %q: %w", rec.Name, err)
	}
	dst = binary.BigEndian.AppendUint16(dst, rec.Type)
	dst = binary.BigEndian.AppendUint16(dst, rec.Class)
	dst = binary.BigEndian.AppendUint32(dst, rec.TTL)
	dst = binary.BigEndian.AppendUint16(dst, uint16(len(rec.RData)))
	dst = append(dst, rec.RData...)
	return dst, nil
}

func encodeName(dst []byte, name string) ([]byte, error) {
	if name == "" {
		return nil, fmt.Errorf("%w: empty name", ErrInvalidName)
	}
	if name == "." {
		return append(dst, 0), nil
	}

	trimmed := name
	if strings.HasSuffix(trimmed, ".") {
		trimmed = trimmed[:len(trimmed)-1]
	}
	if trimmed == "" {
		return nil, fmt.Errorf("%w: %q", ErrInvalidName, name)
	}

	wireLen := 1 // Final root 0x00 octet.
	labelStart := 0
	for i := 0; i <= len(trimmed); i++ {
		if i < len(trimmed) && trimmed[i] != '.' {
			continue
		}
		labelLen := i - labelStart
		if labelLen == 0 || labelLen > MaxLabelLen {
			return nil, fmt.Errorf("%w: label length %d in %q", ErrInvalidLabel, labelLen, name)
		}
		wireLen += 1 + labelLen
		if wireLen > MaxNameWireLen {
			return nil, fmt.Errorf("%w: wire length %d exceeds %d", ErrInvalidName, wireLen, MaxNameWireLen)
		}
		for j := labelStart; j < i; j++ {
			if trimmed[j] == 0 {
				return nil, fmt.Errorf("%w: NUL byte in %q", ErrInvalidLabel, name)
			}
		}
		dst = append(dst, byte(labelLen))
		dst = append(dst, trimmed[labelStart:i]...)
		labelStart = i + 1
	}
	dst = append(dst, 0)
	return dst, nil
}

// ParseMessage decodes an RFC 1035 DNS wire packet with strict bounds checks
// and compression pointer loop protection.
func ParseMessage(pkt []byte) (*Message, error) {
	if len(pkt) < HeaderSize {
		return nil, fmt.Errorf("%w: got %d bytes", ErrShortPacket, len(pkt))
	}

	flags := binary.BigEndian.Uint16(pkt[2:4])
	msg := &Message{
		Header: Header{
			ID:                 binary.BigEndian.Uint16(pkt[0:2]),
			Response:           flags&(1<<15) != 0,
			Opcode:             uint8((flags >> 11) & 0x0F),
			Authoritative:      flags&(1<<10) != 0,
			Truncated:          flags&(1<<9) != 0,
			RecursionDesired:   flags&(1<<8) != 0,
			RecursionAvailable: flags&(1<<7) != 0,
			Rcode:              uint8(flags & 0x0F),
		},
	}

	qdCount := int(binary.BigEndian.Uint16(pkt[4:6]))
	anCount := int(binary.BigEndian.Uint16(pkt[6:8]))
	nsCount := int(binary.BigEndian.Uint16(pkt[8:10]))
	arCount := int(binary.BigEndian.Uint16(pkt[10:12]))

	off := HeaderSize

	// Validate minimum remaining bytes before allocating to prevent OOM on
	// crafted headers declaring large section counts in tiny packets.
	if qdCount*minQuestionLen > len(pkt)-off {
		return nil, fmt.Errorf("%w: qdcount %d exceeds packet size", ErrTruncatedMessage, qdCount)
	}
	if qdCount > 0 {
		msg.Questions = make([]Question, 0, qdCount)
	}
	for range qdCount {
		name, nextOff, err := decodeName(pkt, off)
		if err != nil {
			return nil, fmt.Errorf("parse question name: %w", err)
		}
		if len(pkt)-nextOff < 4 {
			return nil, fmt.Errorf("%w: truncated question fields", ErrTruncatedMessage)
		}
		q := Question{
			Name:  name,
			Type:  binary.BigEndian.Uint16(pkt[nextOff : nextOff+2]),
			Class: binary.BigEndian.Uint16(pkt[nextOff+2 : nextOff+4]),
		}
		msg.Questions = append(msg.Questions, q)
		off = nextOff + 4
	}

	var err error
	msg.Answers, off, err = parseRecords(pkt, off, anCount)
	if err != nil {
		return nil, fmt.Errorf("parse answers: %w", err)
	}
	msg.Authorities, off, err = parseRecords(pkt, off, nsCount)
	if err != nil {
		return nil, fmt.Errorf("parse authorities: %w", err)
	}
	msg.Additionals, _, err = parseRecords(pkt, off, arCount)
	if err != nil {
		return nil, fmt.Errorf("parse additionals: %w", err)
	}
	return msg, nil
}

func parseRecords(pkt []byte, off, count int) ([]Record, int, error) {
	if count == 0 {
		return nil, off, nil
	}
	if count*minRecordLen > len(pkt)-off {
		return nil, off, fmt.Errorf("%w: record count %d exceeds remaining %d bytes", ErrTruncatedMessage, count, len(pkt)-off)
	}

	records := make([]Record, 0, count)
	for range count {
		name, nextOff, err := decodeName(pkt, off)
		if err != nil {
			return nil, off, fmt.Errorf("record name: %w", err)
		}
		if len(pkt)-nextOff < 10 {
			return nil, off, fmt.Errorf("%w: truncated record header", ErrTruncatedMessage)
		}
		rtype := binary.BigEndian.Uint16(pkt[nextOff : nextOff+2])
		rclass := binary.BigEndian.Uint16(pkt[nextOff+2 : nextOff+4])
		ttl := binary.BigEndian.Uint32(pkt[nextOff+4 : nextOff+8])
		rdLen := int(binary.BigEndian.Uint16(pkt[nextOff+8 : nextOff+10]))

		rdataStart := nextOff + 10
		if rdLen > len(pkt)-rdataStart {
			return nil, off, fmt.Errorf("%w: rdata length %d exceeds remaining %d bytes", ErrTruncatedMessage, rdLen, len(pkt)-rdataStart)
		}

		var rdata []byte
		rdataEnd := rdataStart + rdLen
		switch rtype {
		case TypeNS, TypeCNAME, TypePTR:
			if rdLen == 0 {
				return nil, off, fmt.Errorf("%w: empty target name in record type %d", ErrTruncatedMessage, rtype)
			}
			target, endOff, nameErr := decodeName(pkt[:rdataEnd], rdataStart)
			if nameErr != nil {
				return nil, off, fmt.Errorf("record %d target name: %w", rtype, nameErr)
			}
			if endOff != rdataEnd {
				return nil, off, fmt.Errorf("%w: record %d rdata trailing bytes", ErrTruncatedMessage, rtype)
			}
			rdata, err = encodeName(nil, target)
			if err != nil {
				return nil, off, err
			}
		case TypeSOA:
			const soaFixedLen = 20
			if rdLen < 2+soaFixedLen {
				return nil, off, fmt.Errorf("%w: SOA rdata length %d too short", ErrTruncatedMessage, rdLen)
			}
			mname, rnameStart, nameErr := decodeName(pkt[:rdataEnd], rdataStart)
			if nameErr != nil {
				return nil, off, fmt.Errorf("record SOA mname: %w", nameErr)
			}
			rname, trailerStart, nameErr := decodeName(pkt[:rdataEnd], rnameStart)
			if nameErr != nil {
				return nil, off, fmt.Errorf("record SOA rname: %w", nameErr)
			}
			if rdataEnd-trailerStart != soaFixedLen {
				return nil, off, fmt.Errorf("%w: SOA fixed trailer length %d != %d", ErrTruncatedMessage, rdataEnd-trailerStart, soaFixedLen)
			}
			rdata, err = encodeName(nil, mname)
			if err != nil {
				return nil, off, err
			}
			rdata, err = encodeName(rdata, rname)
			if err != nil {
				return nil, off, err
			}
			rdata = append(rdata, pkt[trailerStart:rdataEnd]...)
		case TypeMX:
			if rdLen < 3 {
				return nil, off, fmt.Errorf("%w: MX rdata length %d too short", ErrTruncatedMessage, rdLen)
			}
			exchange, endOff, nameErr := decodeName(pkt[:rdataEnd], rdataStart+2)
			if nameErr != nil {
				return nil, off, fmt.Errorf("record MX exchange: %w", nameErr)
			}
			if endOff != rdataEnd {
				return nil, off, fmt.Errorf("%w: record MX rdata trailing bytes", ErrTruncatedMessage)
			}
			rdata = make([]byte, 2, 2+len(exchange)+2)
			copy(rdata, pkt[rdataStart:rdataStart+2])
			rdata, err = encodeName(rdata, exchange)
			if err != nil {
				return nil, off, err
			}
		default:
			if rdLen > 0 {
				rdata = make([]byte, rdLen)
				copy(rdata, pkt[rdataStart:rdataEnd])
			}
		}

		records = append(records, Record{
			Name:  name,
			Type:  rtype,
			Class: rclass,
			TTL:   ttl,
			RData: rdata,
		})
		off = rdataStart + rdLen
	}
	return records, off, nil
}

func decodeName(pkt []byte, offset int) (string, int, error) {
	if offset < 0 || offset >= len(pkt) {
		return "", 0, fmt.Errorf("%w: name offset %d out of bounds", ErrTruncatedMessage, offset)
	}

	var b strings.Builder
	cur := offset
	nextOff := -1
	hops := 0
	wireLen := 0

	for {
		if cur >= len(pkt) {
			return "", 0, fmt.Errorf("%w: unexpected end of name at offset %d", ErrTruncatedMessage, cur)
		}
		length := pkt[cur]

		if length == 0 {
			wireLen++
			if wireLen > MaxNameWireLen {
				return "", 0, fmt.Errorf("%w: wire length %d exceeds %d", ErrInvalidName, wireLen, MaxNameWireLen)
			}
			if nextOff == -1 {
				nextOff = cur + 1
			}
			if b.Len() == 0 {
				return ".", nextOff, nil
			}
			return b.String(), nextOff, nil
		}

		switch length & 0xC0 {
		case 0xC0:
			if cur+1 >= len(pkt) {
				return "", 0, fmt.Errorf("%w: truncated compression pointer at offset %d", ErrTruncatedMessage, cur)
			}
			ptr := int(length&0x3F)<<8 | int(pkt[cur+1])
			// RFC 1035 Section 4.1.4 pointers must reference a prior occurrence
			// in the message body; strict backward jumps guarantee acyclicity.
			if ptr < HeaderSize || ptr >= cur {
				return "", 0, fmt.Errorf("%w: pointer %d from offset %d", ErrPointerLoop, ptr, cur)
			}
			hops++
			if hops > maxPointerHops {
				return "", 0, fmt.Errorf("%w: exceeded %d compression hops", ErrPointerLoop, maxPointerHops)
			}
			if nextOff == -1 {
				nextOff = cur + 2
			}
			cur = ptr

		case 0x00:
			labelLen := int(length)
			if labelLen > MaxLabelLen {
				return "", 0, fmt.Errorf("%w: label length %d exceeds %d", ErrInvalidLabel, labelLen, MaxLabelLen)
			}
			if cur+1+labelLen > len(pkt) {
				return "", 0, fmt.Errorf("%w: label of %d bytes exceeds packet", ErrTruncatedMessage, labelLen)
			}
			wireLen += 1 + labelLen
			if wireLen+1 > MaxNameWireLen {
				return "", 0, fmt.Errorf("%w: wire length exceeds %d", ErrInvalidName, MaxNameWireLen)
			}
			label := pkt[cur+1 : cur+1+labelLen]
			for _, c := range label {
				if c == '.' || c == 0 {
					return "", 0, fmt.Errorf("%w: forbidden byte 0x%02x in label", ErrInvalidLabel, c)
				}
			}
			b.Write(label)
			b.WriteByte('.')
			cur += 1 + labelLen

		default:
			return "", 0, fmt.Errorf("%w: reserved label flags 0x%02x", ErrInvalidLabel, length&0xC0)
		}
	}
}
