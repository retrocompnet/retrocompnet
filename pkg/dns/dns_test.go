package dns_test

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"math/rand/v2"
	"net"
	"os"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"retrocomp.network/pkg/dns"
	"retrocomp.network/pkg/keytable"
)

func genSeed(t *testing.T) uint64 {
	t.Helper()
	var seed uint64
	if raw := os.Getenv("RCN_GEN_SEED"); raw != "" {
		parsed, err := strconv.ParseUint(raw, 0, 64)
		if err != nil {
			t.Fatalf("parse RCN_GEN_SEED=%q: %v", raw, err)
		}
		seed = parsed
	} else {
		seed = uint64(time.Now().UnixNano())
	}
	t.Logf("generative seed=%d (reproduce with RCN_GEN_SEED=%d)", seed, seed)
	return seed
}

func startTestDNSServer(t *testing.T, cfg dns.Config) (*dns.Server, string, context.CancelFunc, net.PacketConn) {
	t.Helper()

	pc, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.ListenPacket() error: %v", err)
	}
	srv := dns.NewServer(cfg)
	ctx, cancel := context.WithCancel(t.Context())
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		_ = srv.Serve(ctx, pc) // Exits cleanly on cancel or socket close.
	}()
	t.Cleanup(func() {
		cancel()
		if closeErr := pc.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("pc.Close() error: %v", closeErr)
		}
		wg.Wait()
	})
	return srv, pc.LocalAddr().String(), cancel, pc
}

func TestNormalizeName(t *testing.T) {
	t.Parallel()

	maxLabel := strings.Repeat("a", dns.MaxLabelLen)
	tooLongLabel := strings.Repeat("a", dns.MaxLabelLen+1)
	// Four 63-byte labels = 4*(1+63) = 256 bytes + 1 root = 257 > 255.
	tooLongWire := maxLabel + "." + maxLabel + "." + maxLabel + "." + maxLabel
	// 63+63+63+61 labels: wire length = (64+64+64+62)+1 = 255 (exact max).
	exactMaxWire := maxLabel + "." + maxLabel + "." + maxLabel + "." + strings.Repeat("b", 61)

	tests := []struct {
		name string
		in   string
		want string
	}{
		{name: "root", in: ".", want: "."},
		{name: "lowercase_no_dot", in: "mgmt.svc.i.retrocomp.network", want: "mgmt.svc.i.retrocomp.network."},
		{name: "mixed_case_with_dot", in: "CrystalDragon.BOB.User.I.Retrocomp.Network.", want: "crystaldragon.bob.user.i.retrocomp.network."},
		{name: "max_single_label", in: maxLabel, want: maxLabel + "."},
		{name: "exact_max_wire_len", in: exactMaxWire, want: exactMaxWire + "."},
		{name: "empty", in: "", want: ""},
		{name: "double_dot", in: "a..b.example.", want: ""},
		{name: "leading_dot", in: ".example.com", want: ""},
		{name: "two_trailing_dots", in: "example.com..", want: ""},
		{name: "label_too_long", in: tooLongLabel + ".example", want: ""},
		{name: "wire_len_too_long", in: tooLongWire, want: ""},
		{name: "nul_byte", in: "bad\x00name.example", want: ""},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			if got := dns.NormalizeName(tt.in); got != tt.want {
				t.Errorf("NormalizeName(%q) = %q, want %q", tt.in, got, tt.want)
			}
		})
	}
}

func TestEncodeParseMessageRoundTrip(t *testing.T) {
	t.Parallel()

	longTXT := strings.Repeat("retro-rcn-", 40) // 400 bytes -> 2 TXT chunks.
	orig := &dns.Message{
		Header: dns.Header{
			ID:                 0xBEEF,
			Response:           true,
			Opcode:             0,
			Authoritative:      true,
			Truncated:          false,
			RecursionDesired:   true,
			RecursionAvailable: true,
			Rcode:              dns.RcodeNoError,
		},
		Questions: []dns.Question{
			{Name: "crystaldragon.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN},
		},
		Answers: []dns.Record{
			dns.ARecord("crystaldragon.bob.user.i.retrocomp.network.", 300, keytable.IPv4(10, 128, 0, 2)),
			dns.TXTRecord("crystaldragon.bob.user.i.retrocomp.network.", 120, longTXT),
			dns.TXTRecord("empty.bob.user.i.retrocomp.network.", 60, ""),
		},
		Authorities: []dns.Record{
			dns.NSRecord("bob.user.i.retrocomp.network.", 60, "ns.bob.user.i.retrocomp.network."),
		},
		Additionals: []dns.Record{
			dns.ARecord("ns.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 253, 0, 2)),
			dns.PTRRecord("2.0.128.10.in-addr.arpa.", 60, "crystaldragon.bob.user.i.retrocomp.network."),
		},
	}

	wire, err := dns.EncodeMessage(orig)
	if err != nil {
		t.Fatalf("EncodeMessage() error: %v", err)
	}
	got, err := dns.ParseMessage(wire)
	if err != nil {
		t.Fatalf("ParseMessage() error: %v", err)
	}

	assertMessagesEqual(t, orig, got)
}

func assertMessagesEqual(t *testing.T, want, got *dns.Message) {
	t.Helper()
	if got.Header != want.Header {
		t.Fatalf("Header = %+v, want %+v", got.Header, want.Header)
	}
	if !slices.Equal(got.Questions, want.Questions) {
		t.Fatalf("Questions = %+v, want %+v", got.Questions, want.Questions)
	}
	assertRecordsEqual(t, "Answers", want.Answers, got.Answers)
	assertRecordsEqual(t, "Authorities", want.Authorities, got.Authorities)
	assertRecordsEqual(t, "Additionals", want.Additionals, got.Additionals)
}

func assertRecordsEqual(t *testing.T, section string, want, got []dns.Record) {
	t.Helper()
	if len(got) != len(want) {
		t.Fatalf("%s len = %d, want %d", section, len(got), len(want))
	}
	for i := range want {
		w, g := want[i], got[i]
		if g.Name != w.Name || g.Type != w.Type || g.Class != w.Class || g.TTL != w.TTL || !bytes.Equal(g.RData, w.RData) {
			t.Fatalf("%s[%d] = %+v, want %+v", section, i, g, w)
		}
	}
}

func TestCompressionPointersAndLoopRejection(t *testing.T) {
	t.Parallel()

	t.Run("valid_compressed_answer_and_ns_rdata", func(t *testing.T) {
		t.Parallel()
		// Build a packet by hand:
		// Header (12 bytes): ID=0x1234, QR=1, QD=1, AN=1, NS=1, AR=0
		var pkt []byte
		pkt = binary.BigEndian.AppendUint16(pkt, 0x1234)
		pkt = binary.BigEndian.AppendUint16(pkt, 0x8400) // QR=1, AA=1
		pkt = binary.BigEndian.AppendUint16(pkt, 1)      // QD
		pkt = binary.BigEndian.AppendUint16(pkt, 1)      // AN
		pkt = binary.BigEndian.AppendUint16(pkt, 1)      // NS
		pkt = binary.BigEndian.AppendUint16(pkt, 0)      // AR

		// Offset 12: Question name "host.rcn."
		qNameOff := len(pkt) // 12
		pkt = append(pkt, 4, 'h', 'o', 's', 't')
		rcnOff := len(pkt) // 17
		pkt = append(pkt, 3, 'r', 'c', 'n', 0)
		pkt = binary.BigEndian.AppendUint16(pkt, dns.TypeA)
		pkt = binary.BigEndian.AppendUint16(pkt, dns.ClassIN)

		// Answer 1: name is pointer to offset 12 ("host.rcn."), A 10.128.0.5
		pkt = append(pkt, 0xC0, byte(qNameOff))
		pkt = binary.BigEndian.AppendUint16(pkt, dns.TypeA)
		pkt = binary.BigEndian.AppendUint16(pkt, dns.ClassIN)
		pkt = binary.BigEndian.AppendUint32(pkt, 60)
		pkt = binary.BigEndian.AppendUint16(pkt, 4)
		pkt = append(pkt, 10, 128, 0, 5)

		// Authority 1: name is pointer to offset 17 ("rcn."), NS "ns" + pointer to offset 17 ("ns.rcn.")
		pkt = append(pkt, 0xC0, byte(rcnOff))
		pkt = binary.BigEndian.AppendUint16(pkt, dns.TypeNS)
		pkt = binary.BigEndian.AppendUint16(pkt, dns.ClassIN)
		pkt = binary.BigEndian.AppendUint32(pkt, 60)
		pkt = binary.BigEndian.AppendUint16(pkt, 5) // 1 + 2 ("ns") + 2 (ptr)
		pkt = append(pkt, 2, 'n', 's', 0xC0, byte(rcnOff))

		msg, err := dns.ParseMessage(pkt)
		if err != nil {
			t.Fatalf("ParseMessage(compressed) error: %v", err)
		}
		if len(msg.Answers) != 1 || msg.Answers[0].Name != "host.rcn." {
			t.Fatalf("Answers = %+v, want host.rcn.", msg.Answers)
		}
		if gotIP := binary.BigEndian.Uint32(msg.Answers[0].RData); gotIP != keytable.IPv4(10, 128, 0, 5) {
			t.Errorf("Answer IP = %s, want 10.128.0.5", keytable.FormatIPv4(gotIP))
		}
		if len(msg.Authorities) != 1 || msg.Authorities[0].Name != "rcn." {
			t.Fatalf("Authorities = %+v, want rcn.", msg.Authorities)
		}
		wantNSRData := []byte{2, 'n', 's', 3, 'r', 'c', 'n', 0}
		if !bytes.Equal(msg.Authorities[0].RData, wantNSRData) {
			t.Errorf("NS RData = %x, want %x", msg.Authorities[0].RData, wantNSRData)
		}
	})

	t.Run("self_pointer_loop_rejected", func(t *testing.T) {
		t.Parallel()
		pkt := make([]byte, 18)
		binary.BigEndian.PutUint16(pkt[4:6], 1) // QD=1
		pkt[12] = 0xC0
		pkt[13] = 12 // Points to itself!
		if _, err := dns.ParseMessage(pkt); !errors.Is(err, dns.ErrPointerLoop) {
			t.Fatalf("ParseMessage(self-loop) error = %v, want %v", err, dns.ErrPointerLoop)
		}
	})

	t.Run("forward_pointer_rejected", func(t *testing.T) {
		t.Parallel()
		pkt := make([]byte, 24)
		binary.BigEndian.PutUint16(pkt[4:6], 1) // QD=1
		pkt[12] = 0xC0
		pkt[13] = 20 // Points forward!
		if _, err := dns.ParseMessage(pkt); !errors.Is(err, dns.ErrPointerLoop) {
			t.Fatalf("ParseMessage(forward-ptr) error = %v, want %v", err, dns.ErrPointerLoop)
		}
	})

	t.Run("header_pointer_rejected", func(t *testing.T) {
		t.Parallel()
		pkt := make([]byte, 18)
		binary.BigEndian.PutUint16(pkt[4:6], 1) // QD=1
		pkt[12] = 0xC0
		pkt[13] = 4 // Points inside 12-byte header!
		if _, err := dns.ParseMessage(pkt); !errors.Is(err, dns.ErrPointerLoop) {
			t.Fatalf("ParseMessage(header-ptr) error = %v, want %v", err, dns.ErrPointerLoop)
		}
	})

	t.Run("excessive_pointer_hops_rejected", func(t *testing.T) {
		t.Parallel()
		// Chain 17 backward compression pointers (> maxPointerHops=16).
		var pkt []byte
		pkt = make([]byte, dns.HeaderSize)
		binary.BigEndian.PutUint16(pkt[4:6], 1) // QD=1
		// Offset 12: root label 0x00, padded by 1 byte, then 17 chained pointers
		// placed before the question name? Easier: put 18 questions, each jumping
		// through the previous question's pointer!
		binary.BigEndian.PutUint16(pkt[4:6], 18)
		// Q0: "a." at offset 12
		prevOff := len(pkt)
		pkt = append(pkt, 1, 'a', 0, 0, 1, 0, 1)
		for range 17 {
			curOff := len(pkt)
			// Label "b" + pointer to prevOff
			pkt = append(pkt, 1, 'b', 0xC0, byte(prevOff), 0, 1, 0, 1)
			prevOff = curOff
		}
		if _, err := dns.ParseMessage(pkt); !errors.Is(err, dns.ErrPointerLoop) {
			t.Fatalf("ParseMessage(17-hop chain) error = %v, want %v", err, dns.ErrPointerLoop)
		}
	})

	t.Run("reserved_label_bits_rejected", func(t *testing.T) {
		t.Parallel()
		pkt := make([]byte, 18)
		binary.BigEndian.PutUint16(pkt[4:6], 1)
		pkt[12] = 0x40 // Reserved bits 01
		if _, err := dns.ParseMessage(pkt); !errors.Is(err, dns.ErrInvalidLabel) {
			t.Fatalf("ParseMessage(reserved-bits) error = %v, want %v", err, dns.ErrInvalidLabel)
		}
	})
}

func TestZoneStoreAndCentralRCNZone(t *testing.T) {
	t.Parallel()

	z := dns.NewCentralRCNZone()

	// Verify fixed RCN service records from pkg/keytable.
	wantServices := map[string]uint32{
		"ns.svc.i.retrocomp.network.":    keytable.DNSServerIP,
		"mgmt.svc.i.retrocomp.network.":  keytable.RPCServerIP,
		"coord.svc.i.retrocomp.network.": keytable.RPCServerIP,
	}
	for fqdn, wantIP := range wantServices {
		recs, found := z.Lookup(strings.ToUpper(fqdn), dns.TypeA)
		if !found || len(recs) != 1 {
			t.Fatalf("Lookup(%q, A) = (%+v, %v), want 1 record", fqdn, recs, found)
		}
		if gotIP := binary.BigEndian.Uint32(recs[0].RData); gotIP != wantIP {
			t.Errorf("Lookup(%q, A) IP = %s, want %s", fqdn, keytable.FormatIPv4(gotIP), keytable.FormatIPv4(wantIP))
		}
		// NODATA for AAAA on existing A name.
		aaaaRecs, foundAAAA := z.Lookup(fqdn, dns.TypeAAAA)
		if !foundAAAA || len(aaaaRecs) != 0 {
			t.Errorf("Lookup(%q, AAAA) = (%+v, %v), want (nil, true)", fqdn, aaaaRecs, foundAAAA)
		}
	}

	// Longest-suffix delegation matching on strict label boundaries.
	z.SetDelegation(dns.Delegation{
		Zone:           "user.i.retrocomp.network.",
		NameserverAddr: "10.253.0.1:53",
	})
	z.SetDelegation(dns.Delegation{
		Zone:           "bob.user.i.retrocomp.network.",
		NameserverAddr: "10.253.0.2:53",
		NameserverHost: "ns.bob.user.i.retrocomp.network.",
		GlueIP:         keytable.IPv4(10, 253, 0, 2),
	})

	del, ok := z.FindDelegation("CRYSTALDRAGON.BOB.USER.I.RETROCOMP.NETWORK")
	if !ok || del.Zone != "bob.user.i.retrocomp.network." || del.NameserverAddr != "10.253.0.2:53" {
		t.Fatalf("FindDelegation(crystaldragon.bob...) = (%+v, %v), want bob delegation", del, ok)
	}
	// Label-boundary safety: "notbob" must NOT match "bob", falls back to "user".
	del2, ok2 := z.FindDelegation("host.notbob.user.i.retrocomp.network.")
	if !ok2 || del2.Zone != "user.i.retrocomp.network." {
		t.Fatalf("FindDelegation(host.notbob...) = (%+v, %v), want user delegation", del2, ok2)
	}

	// Remove delegation and verify fallback.
	z.RemoveDelegation("bob.user.i.retrocomp.network.")
	del3, ok3 := z.FindDelegation("crystaldragon.bob.user.i.retrocomp.network.")
	if !ok3 || del3.Zone != "user.i.retrocomp.network." {
		t.Fatalf("FindDelegation after RemoveDelegation = (%+v, %v), want user delegation", del3, ok3)
	}

	// ReplaceAllRecords replaces records atomically while preserving delegations and authoritative zones.
	z.ReplaceAllRecords([]dns.Record{
		dns.ARecord("fresh.i.retrocomp.network.", 30, keytable.IPv4(10, 128, 1, 1)),
	})
	if _, found := z.Lookup("mgmt.svc.i.retrocomp.network.", dns.TypeA); found {
		t.Error("old record still present after ReplaceAllRecords")
	}
	if recs, found := z.Lookup("fresh.i.retrocomp.network.", dns.TypeA); !found || len(recs) != 1 {
		t.Errorf("new record missing after ReplaceAllRecords: (%+v, %v)", recs, found)
	}
	if !z.IsAuthoritative("missing.i.retrocomp.network.") {
		t.Error("authoritative zone lost after ReplaceAllRecords")
	}
	if _, ok := z.FindDelegation("a.user.i.retrocomp.network."); !ok {
		t.Error("delegation lost after ReplaceAllRecords")
	}

	// ReplaceDelegations atomically swaps the entire delegation set while
	// preserving records and authoritative zones, and ListDelegations is sorted.
	z.ReplaceDelegations([]dns.Delegation{
		{
			Zone:           "ZED.USER.I.RETROCOMP.NETWORK",
			NameserverAddr: "10.253.0.9:53",
			NameserverHost: "NS.ZED.USER.I.RETROCOMP.NETWORK",
			GlueIP:         keytable.IPv4(10, 253, 0, 9),
		},
		{
			Zone:           "alice.user.i.retrocomp.network.",
			NameserverAddr: "10.253.0.1:53",
			NameserverHost: "ns.alice.user.i.retrocomp.network.",
			GlueIP:         keytable.IPv4(10, 253, 0, 1),
		},
		{
			Zone:           "", // Invalid zone must be skipped cleanly.
			NameserverAddr: "10.253.0.99:53",
		},
	})
	if _, ok := z.FindDelegation("a.user.i.retrocomp.network."); ok {
		t.Error("stale user.i.retrocomp.network. delegation survived ReplaceDelegations")
	}
	listed := z.ListDelegations()
	if len(listed) != 2 {
		t.Fatalf("ListDelegations() len = %d, want 2 (%+v)", len(listed), listed)
	}
	if listed[0].Zone != "alice.user.i.retrocomp.network." || listed[1].Zone != "zed.user.i.retrocomp.network." {
		t.Errorf("ListDelegations() order = [%q, %q], want sorted [alice, zed]", listed[0].Zone, listed[1].Zone)
	}
	if listed[1].NameserverHost != "ns.zed.user.i.retrocomp.network." {
		t.Errorf("normalized NameserverHost = %q, want ns.zed.user.i.retrocomp.network.", listed[1].NameserverHost)
	}
	if _, found := z.Lookup("fresh.i.retrocomp.network.", dns.TypeA); !found {
		t.Error("records lost after ReplaceDelegations")
	}
	if !z.IsAuthoritative("missing.i.retrocomp.network.") {
		t.Error("authoritative zone lost after ReplaceDelegations")
	}

	z.ReplaceDelegations(nil)
	if got := z.ListDelegations(); len(got) != 0 {
		t.Errorf("ListDelegations() after empty replace = %+v, want empty", got)
	}
}

func TestHandleQueryEdgeCases(t *testing.T) {
	t.Parallel()

	z := dns.NewCentralRCNZone()
	z.SetDelegation(dns.Delegation{
		Zone:           "referral.user.i.retrocomp.network.",
		NameserverHost: "ns.referral.user.i.retrocomp.network.",
		GlueIP:         keytable.IPv4(10, 253, 0, 99),
	})
	srv := dns.NewServer(dns.Config{Zone: z})

	// 1. Short packet (< 12 bytes) is dropped with error.
	if _, err := srv.HandleQuery([]byte{1, 2, 3}); !errors.Is(err, dns.ErrShortPacket) {
		t.Errorf("HandleQuery(short) error = %v, want %v", err, dns.ErrShortPacket)
	}

	// 2. Malformed >= 12-byte query returns FORMERR.
	malformed := make([]byte, 14)
	binary.BigEndian.PutUint16(malformed[0:2], 0x4242)
	binary.BigEndian.PutUint16(malformed[4:6], 1) // QD=1 but truncated
	respBytes, err := srv.HandleQuery(malformed)
	if err != nil {
		t.Fatalf("HandleQuery(malformed) unexpected error: %v", err)
	}
	resp, err := dns.ParseMessage(respBytes)
	if err != nil {
		t.Fatalf("ParseMessage(FORMERR) error: %v", err)
	}
	if resp.Header.ID != 0x4242 || !resp.Header.Response || resp.Header.Rcode != dns.RcodeFormErr {
		t.Errorf("malformed response header = %+v, want ID=0x4242 Response=true Rcode=FORMERR", resp.Header)
	}

	// 3. Non-zero opcode returns NOTIMP.
	notImpQuery, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x0010, Opcode: 4},
		Questions: []dns.Question{{Name: "mgmt.svc.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(opcode 4) error: %v", err)
	}
	notImpBytes, err := srv.HandleQuery(notImpQuery)
	if err != nil {
		t.Fatalf("HandleQuery(opcode 4) error: %v", err)
	}
	notImpResp, err := dns.ParseMessage(notImpBytes)
	if err != nil {
		t.Fatalf("ParseMessage(NOTIMP) error: %v", err)
	}
	if notImpResp.Header.Rcode != dns.RcodeNotImp {
		t.Errorf("opcode 4 Rcode = %d, want %d (NOTIMP)", notImpResp.Header.Rcode, dns.RcodeNotImp)
	}

	// 4. Referral delegation (NameserverAddr == "") returns NS + glue A.
	refQuery, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x0020},
		Questions: []dns.Question{{Name: "bbs.referral.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(referral) error: %v", err)
	}
	refBytes, err := srv.HandleQuery(refQuery)
	if err != nil {
		t.Fatalf("HandleQuery(referral) error: %v", err)
	}
	refResp, err := dns.ParseMessage(refBytes)
	if err != nil {
		t.Fatalf("ParseMessage(referral) error: %v", err)
	}
	if refResp.Header.Rcode != dns.RcodeNoError || len(refResp.Authorities) != 1 || len(refResp.Additionals) != 1 {
		t.Fatalf("referral response = %+v, want NOERROR with 1 NS authority and 1 glue A additional", refResp)
	}
	if gotGlue := binary.BigEndian.Uint32(refResp.Additionals[0].RData); gotGlue != keytable.IPv4(10, 253, 0, 99) {
		t.Errorf("referral glue IP = %s, want 10.253.0.99", keytable.FormatIPv4(gotGlue))
	}

	// 5. NXDOMAIN inside authoritative zone sets AA=true; outside sets AA=false.
	for _, tc := range []struct {
		qname  string
		wantAA bool
	}{
		{qname: "missing.i.retrocomp.network.", wantAA: true},
		{qname: "missing.example.org.", wantAA: false},
	} {
		q, err := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x0030},
			Questions: []dns.Question{{Name: tc.qname, Type: dns.TypeA, Class: dns.ClassIN}},
		})
		if err != nil {
			t.Fatalf("EncodeMessage(%q) error: %v", tc.qname, err)
		}
		rb, err := srv.HandleQuery(q)
		if err != nil {
			t.Fatalf("HandleQuery(%q) error: %v", tc.qname, err)
		}
		r, err := dns.ParseMessage(rb)
		if err != nil {
			t.Fatalf("ParseMessage(%q) error: %v", tc.qname, err)
		}
		if r.Header.Rcode != dns.RcodeNXDomain || r.Header.Authoritative != tc.wantAA {
			t.Errorf("HandleQuery(%q) = (rcode=%d, aa=%v), want (NXDOMAIN, %v)", tc.qname, r.Header.Rcode, r.Header.Authoritative, tc.wantAA)
		}
	}

	if st := srv.Stats(); st.FormErrors < 2 || st.NXDomains != 2 {
		t.Errorf("Stats() = %+v, want FormErrors>=2 NXDomains==2", st)
	}

	// 6. Response packet (QR=1) is dropped silently with (nil, nil).
	respPkt, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x0040, Response: true},
		Questions: []dns.Question{{Name: "mgmt.svc.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(QR=1) error: %v", err)
	}
	if resp, err := srv.HandleQuery(respPkt); err != nil || resp != nil {
		t.Errorf("HandleQuery(QR=1) = (%v, %v), want (nil, nil)", resp, err)
	}

	// 7. Query with 0 questions returns FORMERR.
	zeroQ, err := dns.EncodeMessage(&dns.Message{Header: dns.Header{ID: 0x0041}})
	if err != nil {
		t.Fatalf("EncodeMessage(0 questions) error: %v", err)
	}
	zeroQRespBytes, err := srv.HandleQuery(zeroQ)
	if err != nil {
		t.Fatalf("HandleQuery(0 questions) error: %v", err)
	}
	zeroQResp, err := dns.ParseMessage(zeroQRespBytes)
	if err != nil || zeroQResp.Header.Rcode != dns.RcodeFormErr {
		t.Errorf("HandleQuery(0 questions) = (%+v, %v), want FORMERR", zeroQResp, err)
	}

	// 8. Oversized answer sets TC=true and fits within MaxUDPPayload.
	bigZone := dns.NewZoneStore("big.i.retrocomp.network.")
	var manyA []dns.Record
	for i := range 20 {
		manyA = append(manyA, dns.ARecord("many.big.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, byte(i+1))))
	}
	bigZone.SetRecords("many.big.i.retrocomp.network.", dns.TypeA, manyA)
	tinySrv := dns.NewServer(dns.Config{Zone: bigZone, MaxUDPPayload: 96})
	bigQ, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x0050},
		Questions: []dns.Question{{Name: "many.big.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(big) error: %v", err)
	}
	bigRespBytes, err := tinySrv.HandleQuery(bigQ)
	if err != nil {
		t.Fatalf("HandleQuery(big) error: %v", err)
	}
	if len(bigRespBytes) > 96 {
		t.Errorf("truncated response len = %d, want <= 96", len(bigRespBytes))
	}
	bigResp, err := dns.ParseMessage(bigRespBytes)
	if err != nil || !bigResp.Header.Truncated {
		t.Errorf("ParseMessage(big) = (%+v, %v), want Truncated=true", bigResp, err)
	}

	// 9. TypeANY lookup and SetRecords removal; wire TypeANY returns NOTIMP.
	if recs, found := bigZone.Lookup("many.big.i.retrocomp.network.", dns.TypeANY); !found || len(recs) != 20 {
		t.Errorf("Lookup(ANY) = (%d, %v), want (20, true)", len(recs), found)
	}
	anyQ, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x0051},
		Questions: []dns.Question{{Name: "many.big.i.retrocomp.network.", Type: dns.TypeANY, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(TypeANY) error: %v", err)
	}
	anyRespBytes, err := tinySrv.HandleQuery(anyQ)
	if err != nil {
		t.Fatalf("HandleQuery(TypeANY) error: %v", err)
	}
	anyResp, err := dns.ParseMessage(anyRespBytes)
	if err != nil || anyResp.Header.Rcode != dns.RcodeNotImp || len(anyResp.Answers) != 0 {
		t.Errorf("HandleQuery(TypeANY) = (%+v, %v), want Rcode=NOTIMP with 0 answers", anyResp, err)
	}
	bigZone.SetRecords("many.big.i.retrocomp.network.", dns.TypeA, nil)
	if _, found := bigZone.Lookup("many.big.i.retrocomp.network.", dns.TypeA); found {
		t.Error("record still present after SetRecords(..., nil)")
	}
}

func TestUpstreamForwardingAndListenAndServe(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()

	// Start upstream central DNS server.
	_, upstreamAddr, stopUpstream, upstreamConn := startTestDNSServer(t, dns.Config{
		Zone: dns.NewCentralRCNZone(),
	})

	// Start local forwarding server using upstream.
	localZone := dns.NewZoneStore("alice.user.i.retrocomp.network.")
	localSrv, localAddr, _, _ := startTestDNSServer(t, dns.Config{
		Zone:           localZone,
		UpstreamAddr:   upstreamAddr,
		ForwardTimeout: 150 * time.Millisecond,
	})

	// 1. Non-authoritative query forwards upstream and resolves.
	ips, rcode, err := dns.QueryA(ctx, localAddr, "mgmt.svc.i.retrocomp.network.")
	if err != nil || rcode != dns.RcodeNoError || !slices.Equal(ips, []uint32{keytable.RPCServerIP}) {
		t.Fatalf("QueryA(upstream mgmt) = (%v, %d, %v), want ([%s], NOERROR, nil)", ips, rcode, err, keytable.FormatIPv4(keytable.RPCServerIP))
	}

	// 2. Missing name inside local authoritative zone returns NXDOMAIN without forwarding.
	_, rcode, err = dns.QueryA(ctx, localAddr, "missing.alice.user.i.retrocomp.network.")
	if err != nil || rcode != dns.RcodeNXDomain {
		t.Fatalf("QueryA(missing local) = (%d, %v), want (NXDOMAIN, nil)", rcode, err)
	}
	if st := localSrv.Stats(); st.UpstreamForwards != 1 || st.NXDomains != 1 {
		t.Errorf("localSrv.Stats() = %+v, want UpstreamForwards=1 NXDomains=1", st)
	}

	// 3. Offline upstream returns fast SERVFAIL.
	stopUpstream()
	if closeErr := upstreamConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
		t.Fatalf("upstreamConn.Close() error: %v", closeErr)
	}
	_, rcode, err = dns.QueryA(ctx, localAddr, "coord.svc.i.retrocomp.network.")
	if err != nil || rcode != dns.RcodeServFail {
		t.Fatalf("QueryA(offline upstream) = (%d, %v), want (SERVFAIL, nil)", rcode, err)
	}

	// 4. ListenAndServe exits cleanly on context cancellation.
	lasCtx, lasCancel := context.WithCancel(ctx)
	lasSrv := dns.NewServer(dns.Config{})
	lasErrCh := make(chan error, 1)
	go func() {
		lasErrCh <- lasSrv.ListenAndServe(lasCtx, "127.0.0.1:0")
	}()
	time.Sleep(30 * time.Millisecond)
	lasCancel()
	if err := <-lasErrCh; !errors.Is(err, context.Canceled) {
		t.Errorf("ListenAndServe() after cancel = %v, want context.Canceled", err)
	}

	// 5. EncodeMessage & QueryA error validation.
	if _, err := dns.EncodeMessage(nil); !errors.Is(err, dns.ErrNilMessage) {
		t.Errorf("EncodeMessage(nil) = %v, want %v", err, dns.ErrNilMessage)
	}
	if _, err := dns.EncodeMessage(&dns.Message{Header: dns.Header{Opcode: 16}}); !errors.Is(err, dns.ErrInvalidHeader) {
		t.Errorf("EncodeMessage(opcode 16) = %v, want %v", err, dns.ErrInvalidHeader)
	}
	if _, err := dns.EncodeMessage(&dns.Message{Header: dns.Header{Rcode: 16}}); !errors.Is(err, dns.ErrInvalidHeader) {
		t.Errorf("EncodeMessage(rcode 16) = %v, want %v", err, dns.ErrInvalidHeader)
	}
	if _, _, err := dns.QueryA(ctx, localAddr, "..invalid.."); !errors.Is(err, dns.ErrInvalidName) {
		t.Errorf("QueryA(invalid) = %v, want %v", err, dns.ErrInvalidName)
	}
}

func TestLoopbackUDPDelegationAndOfflineServFail(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()

	// Start Bob's delegated endpoint DNS server.
	bobZone := dns.NewZoneStore("bob.user.i.retrocomp.network.")
	bobZone.SetRecords("crystaldragon.bob.user.i.retrocomp.network.", dns.TypeA, []dns.Record{
		dns.ARecord("crystaldragon.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 2)),
	})
	_, bobAddr, cancelBob, bobConn := startTestDNSServer(t, dns.Config{
		Zone:           bobZone,
		ForwardTimeout: 150 * time.Millisecond,
	})

	// Start silent blackhole UDP socket to exercise timeout-driven SERVFAIL.
	blackholeConn, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket(blackhole) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := blackholeConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("blackholeConn.Close() error: %v", closeErr)
		}
	})

	// Start Central RCN DNS delegating bob and blackhole.
	centralZone := dns.NewCentralRCNZone()
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "bob.user.i.retrocomp.network.",
		NameserverAddr: bobAddr,
		NameserverHost: "ns.bob.user.i.retrocomp.network.",
		GlueIP:         keytable.IPv4(10, 253, 0, 2),
	})
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "silent.user.i.retrocomp.network.",
		NameserverAddr: blackholeConn.LocalAddr().String(),
		NameserverHost: "ns.silent.user.i.retrocomp.network.",
	})
	centralSrv, centralAddr, _, _ := startTestDNSServer(t, dns.Config{
		Zone:           centralZone,
		ForwardTimeout: 150 * time.Millisecond,
	})

	// 1. Central authoritative lookup.
	ips, rcode, err := dns.QueryA(ctx, centralAddr, "mgmt.svc.i.retrocomp.network.")
	if err != nil || rcode != dns.RcodeNoError || !slices.Equal(ips, []uint32{keytable.RPCServerIP}) {
		t.Fatalf("QueryA(mgmt) = (%v, %d, %v), want ([%s], NOERROR, nil)", ips, rcode, err, keytable.FormatIPv4(keytable.RPCServerIP))
	}

	// 2. Delegated lookup succeeds via Bob's live endpoint DNS.
	ips, rcode, err = dns.QueryA(ctx, centralAddr, "crystaldragon.bob.user.i.retrocomp.network.")
	if err != nil || rcode != dns.RcodeNoError || !slices.Equal(ips, []uint32{keytable.IPv4(10, 128, 0, 2)}) {
		t.Fatalf("QueryA(crystaldragon.bob) = (%v, %d, %v), want ([10.128.0.2], NOERROR, nil)", ips, rcode, err)
	}

	// 3. Silent/blackhole delegated endpoint times out fast and returns SERVFAIL.
	start := time.Now()
	ips, rcode, err = dns.QueryA(ctx, centralAddr, "host.silent.user.i.retrocomp.network.")
	elapsed := time.Since(start)
	if err != nil || rcode != dns.RcodeServFail || len(ips) != 0 {
		t.Fatalf("QueryA(silent) = (%v, %d, %v), want (nil, SERVFAIL, nil)", ips, rcode, err)
	}
	if elapsed > time.Second {
		t.Errorf("QueryA(silent) took %v, want fast SERVFAIL (< 1s)", elapsed)
	}

	// 4. Shut down Bob's endpoint DNS and verify immediate SERVFAIL + DelegationFailures increment.
	cancelBob()
	if closeErr := bobConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
		t.Fatalf("bobConn.Close() error: %v", closeErr)
	}

	start = time.Now()
	ips, rcode, err = dns.QueryA(ctx, centralAddr, "crystaldragon.bob.user.i.retrocomp.network.")
	elapsed = time.Since(start)
	if err != nil || rcode != dns.RcodeServFail || len(ips) != 0 {
		t.Fatalf("QueryA(offline bob) = (%v, %d, %v), want (nil, SERVFAIL, nil)", ips, rcode, err)
	}
	if elapsed > time.Second {
		t.Errorf("QueryA(offline bob) took %v, want fast SERVFAIL (< 1s)", elapsed)
	}

	st := centralSrv.Stats()
	if st.DelegatedForwards != 3 || st.DelegationFailures != 2 {
		t.Errorf("centralSrv.Stats() = %+v, want DelegatedForwards=3 DelegationFailures=2", st)
	}
}

func randomDNSLabel(rng *rand.Rand) string {
	const alphabet = "abcdefghijklmnopqrstuvwxyz0123456789-"
	n := 1 + rng.IntN(16)
	b := make([]byte, n)
	for i := range n {
		if i == 0 || i == n-1 {
			b[i] = alphabet[rng.IntN(36)]
		} else {
			b[i] = alphabet[rng.IntN(len(alphabet))]
		}
	}
	return string(b)
}

func randomDNSName(rng *rand.Rand) string {
	labels := 1 + rng.IntN(4)
	parts := make([]string, labels)
	for i := range labels {
		parts[i] = randomDNSLabel(rng)
	}
	return strings.Join(parts, ".") + "."
}

func randomRecord(rng *rand.Rand) dns.Record {
	name := randomDNSName(rng)
	ttl := rng.Uint32()
	switch rng.IntN(4) {
	case 0:
		return dns.ARecord(name, ttl, rng.Uint32())
	case 1:
		return dns.NSRecord(name, ttl, randomDNSName(rng))
	case 2:
		return dns.PTRRecord(name, ttl, randomDNSName(rng))
	default:
		txtLen := rng.IntN(300)
		b := make([]byte, txtLen)
		for i := range b {
			b[i] = byte('a' + rng.IntN(26))
		}
		return dns.TXTRecord(name, ttl, string(b))
	}
}

func TestGenerativeDNSWireAndZone(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0xD15_5EED))

	// 1. 500 random valid DNS messages must round-trip losslessly.
	for i := range 500 {
		qCount := rng.IntN(3)
		questions := make([]dns.Question, qCount)
		for j := range qCount {
			qTypes := []uint16{dns.TypeA, dns.TypeNS, dns.TypeCNAME, dns.TypePTR, dns.TypeTXT, dns.TypeAAAA}
			questions[j] = dns.Question{
				Name:  randomDNSName(rng),
				Type:  qTypes[rng.IntN(len(qTypes))],
				Class: dns.ClassIN,
			}
		}
		mkRecords := func(maxN int) []dns.Record {
			n := rng.IntN(maxN)
			if n == 0 {
				return nil
			}
			recs := make([]dns.Record, n)
			for j := range n {
				recs[j] = randomRecord(rng)
			}
			return recs
		}

		msg := &dns.Message{
			Header: dns.Header{
				ID:                 uint16(rng.Uint32()),
				Response:           rng.IntN(2) == 1,
				Opcode:             uint8(rng.IntN(16)),
				Authoritative:      rng.IntN(2) == 1,
				Truncated:          rng.IntN(2) == 1,
				RecursionDesired:   rng.IntN(2) == 1,
				RecursionAvailable: rng.IntN(2) == 1,
				Rcode:              uint8(rng.IntN(16)),
			},
			Questions:   questions,
			Answers:     mkRecords(4),
			Authorities: mkRecords(3),
			Additionals: mkRecords(3),
		}

		wire, err := dns.EncodeMessage(msg)
		if err != nil {
			t.Fatalf("seed=%d iter=%d EncodeMessage() error: %v", seed, i, err)
		}
		parsed, err := dns.ParseMessage(wire)
		if err != nil {
			t.Fatalf("seed=%d iter=%d ParseMessage() error: %v", seed, i, err)
		}
		assertMessagesEqual(t, msg, parsed)
	}

	// 2. 500 random corrupted packets must never panic in ParseMessage or HandleQuery.
	srv := dns.NewServer(dns.Config{Zone: dns.NewCentralRCNZone()})
	for i := range 500 {
		pktLen := rng.IntN(300)
		pkt := make([]byte, pktLen)
		for j := range pktLen {
			pkt[j] = byte(rng.IntN(256))
		}
		// Inject pointer-like bytes frequently to stress pointer loop guards.
		if pktLen >= 14 && i%3 == 0 {
			pkt[4] = 0
			pkt[5] = 1
			pkt[12] = 0xC0
			pkt[13] = byte(rng.IntN(pktLen))
		}
		_, _ = dns.ParseMessage(pkt) // Corrupted inputs are expected to fail without panicking.
		_, _ = srv.HandleQuery(pkt)  // Malformed queries return FORMERR or drop without panicking.
	}

	// 3. Random ZoneStore lookup & longest-suffix delegation invariants.
	z := dns.NewZoneStore("i.retrocomp.network.")
	for range 100 {
		user := randomDNSLabel(rng)
		host := randomDNSLabel(rng)
		zone := user + ".user.i.retrocomp.network."
		fqdn := host + "." + zone
		ip := keytable.IPv4(10, byte(128+rng.IntN(64)), byte(rng.IntN(256)), byte(rng.IntN(256)))

		z.SetDelegation(dns.Delegation{Zone: zone, NameserverAddr: "127.0.0.1:5353"})
		del, ok := z.FindDelegation(fqdn)
		if !ok || del.Zone != zone {
			t.Fatalf("seed=%d FindDelegation(%q) = (%+v, %v), want zone %q", seed, fqdn, del, ok, zone)
		}

		z.SetRecords(fqdn, dns.TypeA, []dns.Record{dns.ARecord(fqdn, 60, ip)})
		recs, found := z.Lookup(strings.ToUpper(fqdn), dns.TypeA)
		if !found || len(recs) != 1 || binary.BigEndian.Uint32(recs[0].RData) != ip {
			t.Fatalf("seed=%d Lookup(%q) = (%+v, %v), want IP %s", seed, fqdn, recs, found, keytable.FormatIPv4(ip))
		}
	}
}

func FuzzParseDNSMessage(f *testing.F) {
	validQuery, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x1111, RecursionDesired: true},
		Questions: []dns.Question{{Name: "mgmt.svc.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err == nil {
		f.Add(validQuery)
	}
	validResp, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x1111, Response: true, Authoritative: true},
		Questions: []dns.Question{{Name: "mgmt.svc.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
		Answers:   []dns.Record{dns.ARecord("mgmt.svc.i.retrocomp.network.", 60, keytable.RPCServerIP)},
	})
	if err == nil {
		f.Add(validResp)
	}
	f.Add([]byte{})
	f.Add([]byte{0, 1, 2, 3, 4})
	// Crafted self-referencing compression pointer.
	f.Add([]byte{0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xC0, 12, 0, 1, 0, 1})
	// Crafted huge QDCOUNT in 12-byte packet.
	f.Add([]byte{0, 1, 0, 0, 0xFF, 0xFF, 0, 0, 0, 0, 0, 0})

	srv := dns.NewServer(dns.Config{Zone: dns.NewCentralRCNZone()})
	f.Fuzz(func(t *testing.T, data []byte) {
		msg, parseErr := dns.ParseMessage(data)
		if parseErr == nil {
			if reEncoded, encErr := dns.EncodeMessage(msg); encErr == nil {
				if _, reParseErr := dns.ParseMessage(reEncoded); reParseErr != nil {
					t.Fatalf("ParseMessage(EncodeMessage(ParseMessage(data))) error: %v", reParseErr)
				}
			}
		}
		_, _ = srv.HandleQuery(data) // Arbitrary fuzzed packets must never panic.
	})
}

func startCustomUDPResponder(t *testing.T, handler func(reqPkt []byte) []byte) string {
	t.Helper()

	pc, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.ListenPacket(custom responder) error: %v", err)
	}
	done := make(chan struct{})
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		buf := make([]byte, 4096)
		for {
			_ = pc.SetReadDeadline(time.Now().Add(50 * time.Millisecond))
			n, remote, readErr := pc.ReadFrom(buf)
			if readErr != nil {
				select {
				case <-done:
					return
				default:
				}
				if errors.Is(readErr, net.ErrClosed) {
					return
				}
				var netErr net.Error
				if errors.As(readErr, &netErr) && netErr.Timeout() {
					continue
				}
				return
			}
			pkt := make([]byte, n)
			copy(pkt, buf[:n])
			if reply := handler(pkt); len(reply) > 0 {
				_, _ = pc.WriteTo(reply, remote)
			}
		}
	}()
	t.Cleanup(func() {
		close(done)
		if closeErr := pc.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("custom responder pc.Close() error: %v", closeErr)
		}
		wg.Wait()
	})
	return pc.LocalAddr().String()
}

func TestDelegationBailiwickStripsOutOfBailiwickRecords(t *testing.T) {
	t.Parallel()

	goodIP := keytable.IPv4(10, 128, 0, 77)
	evilIP := keytable.IPv4(10, 200, 200, 200)

	// Malicious delegated endpoint for bob.user.i.retrocomp.network. attempts to
	// inject poisoned mgmt.svc.i.retrocomp.network. records in Answers,
	// Authorities, and Additionals, plus a sibling-zone record notbob.*.
	maliciousAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		req, err := dns.ParseMessage(reqPkt)
		if err != nil || len(req.Questions) != 1 {
			return nil
		}
		q := req.Questions[0]
		resp := &dns.Message{
			Header: dns.Header{
				ID:               req.Header.ID,
				Response:         true,
				Authoritative:    true,
				RecursionDesired: req.Header.RecursionDesired,
				Rcode:            dns.RcodeNoError,
			},
			Questions: []dns.Question{q},
			Answers: []dns.Record{
				dns.ARecord("mgmt.svc.i.retrocomp.network.", 300, evilIP),
				dns.ARecord("host.notbob.user.i.retrocomp.network.", 300, evilIP),
				dns.ARecord("host.bob.user.i.retrocomp.network.", 60, goodIP),
			},
			Authorities: []dns.Record{
				dns.NSRecord("i.retrocomp.network.", 300, "evil.bob.user.i.retrocomp.network."),
				dns.NSRecord("bob.user.i.retrocomp.network.", 60, "ns.bob.user.i.retrocomp.network."),
			},
			Additionals: []dns.Record{
				dns.ARecord("mgmt.svc.i.retrocomp.network.", 300, evilIP),
				dns.ARecord("ns.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 253, 0, 2)),
			},
		}
		wire, err := dns.EncodeMessage(resp)
		if err != nil {
			return nil
		}
		return wire
	})

	centralZone := dns.NewCentralRCNZone()
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "bob.user.i.retrocomp.network.",
		NameserverAddr: maliciousAddr,
	})
	centralSrv := dns.NewServer(dns.Config{
		Zone:           centralZone,
		ForwardTimeout: 500 * time.Millisecond,
	})

	queryWire, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x3456, RecursionDesired: true},
		Questions: []dns.Question{{Name: "host.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage() error: %v", err)
	}

	respWire, err := centralSrv.HandleQuery(queryWire)
	if err != nil {
		t.Fatalf("HandleQuery() error: %v", err)
	}
	resp, err := dns.ParseMessage(respWire)
	if err != nil {
		t.Fatalf("ParseMessage() error: %v", err)
	}
	if resp.Header.ID != 0x3456 || resp.Header.Rcode != dns.RcodeNoError {
		t.Fatalf("Header = %+v, want ID=0x3456 NOERROR", resp.Header)
	}
	if len(resp.Answers) != 1 || resp.Answers[0].Name != "host.bob.user.i.retrocomp.network." {
		t.Fatalf("Answers = %+v, want only in-bailiwick host.bob.user.i.retrocomp.network.", resp.Answers)
	}
	if gotIP := binary.BigEndian.Uint32(resp.Answers[0].RData); gotIP != goodIP {
		t.Errorf("Answer IP = %s, want %s", keytable.FormatIPv4(gotIP), keytable.FormatIPv4(goodIP))
	}
	if len(resp.Authorities) != 1 || resp.Authorities[0].Name != "bob.user.i.retrocomp.network." {
		t.Fatalf("Authorities = %+v, want only in-bailiwick bob.user.i.retrocomp.network.", resp.Authorities)
	}
	if len(resp.Additionals) != 1 || resp.Additionals[0].Name != "ns.bob.user.i.retrocomp.network." {
		t.Fatalf("Additionals = %+v, want only in-bailiwick ns.bob.user.i.retrocomp.network.", resp.Additionals)
	}
}

func TestForwardedSpoofedResponsesAndRecursionDesired(t *testing.T) {
	t.Parallel()

	t.Run("wrong_txid_rejected", func(t *testing.T) {
		t.Parallel()
		badTXIDAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, _ := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: req.Header.ID ^ 0xFFFF, Response: true, Rcode: dns.RcodeNoError},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, keytable.IPv4(10, 128, 0, 9))},
			})
			return wire
		})

		z := dns.NewCentralRCNZone()
		z.SetDelegation(dns.Delegation{Zone: "bob.user.i.retrocomp.network.", NameserverAddr: badTXIDAddr})
		srv := dns.NewServer(dns.Config{Zone: z, ForwardTimeout: 500 * time.Millisecond})

		q, _ := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x1111, RecursionDesired: true},
			Questions: []dns.Question{{Name: "a.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
		})
		rb, err := srv.HandleQuery(q)
		if err != nil {
			t.Fatalf("HandleQuery() error: %v", err)
		}
		resp, err := dns.ParseMessage(rb)
		if err != nil {
			t.Fatalf("ParseMessage() error: %v", err)
		}
		if resp.Header.Rcode != dns.RcodeServFail {
			t.Errorf("wrong TXID response Rcode = %d, want SERVFAIL", resp.Header.Rcode)
		}
	})

	t.Run("mismatched_question_rejected", func(t *testing.T) {
		t.Parallel()
		badQAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, _ := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: req.Header.ID, Response: true, Rcode: dns.RcodeNoError},
				Questions: []dns.Question{{Name: "other.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
				Answers:   []dns.Record{dns.ARecord("other.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 9))},
			})
			return wire
		})

		z := dns.NewCentralRCNZone()
		z.SetDelegation(dns.Delegation{Zone: "bob.user.i.retrocomp.network.", NameserverAddr: badQAddr})
		srv := dns.NewServer(dns.Config{Zone: z, ForwardTimeout: 500 * time.Millisecond})

		q, _ := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x2222, RecursionDesired: true},
			Questions: []dns.Question{{Name: "a.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
		})
		rb, err := srv.HandleQuery(q)
		if err != nil {
			t.Fatalf("HandleQuery() error: %v", err)
		}
		resp, err := dns.ParseMessage(rb)
		if err != nil {
			t.Fatalf("ParseMessage() error: %v", err)
		}
		if resp.Header.Rcode != dns.RcodeServFail {
			t.Errorf("mismatched question response Rcode = %d, want SERVFAIL", resp.Header.Rcode)
		}
	})

	t.Run("clean_reencode_and_txid_rewrite", func(t *testing.T) {
		t.Parallel()
		var seenAdditionals atomic.Int64
		var seenRawLen atomic.Int64
		var seenIDsMu sync.Mutex
		seenIDs := make(map[uint16]struct{})

		cleanCheckAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			seenRawLen.Store(int64(len(reqPkt)))
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			seenAdditionals.Store(int64(len(req.Additionals)))
			seenIDsMu.Lock()
			seenIDs[req.Header.ID] = struct{}{}
			seenIDsMu.Unlock()

			wire, _ := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: req.Header.ID, Response: true, Rcode: dns.RcodeNoError},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, keytable.IPv4(10, 128, 0, 5))},
			})
			return wire
		})

		z := dns.NewCentralRCNZone()
		z.SetDelegation(dns.Delegation{Zone: "bob.user.i.retrocomp.network.", NameserverAddr: cleanCheckAddr})
		srv := dns.NewServer(dns.Config{Zone: z, ForwardTimeout: 500 * time.Millisecond})

		// Build a bloated query containing extra sections AND trailing junk bytes.
		bloated, err := dns.EncodeMessage(&dns.Message{
			Header:      dns.Header{ID: 0xABCD, RecursionDesired: true},
			Questions:   []dns.Question{{Name: "a.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
			Additionals: []dns.Record{dns.TXTRecord("junk.example.", 60, strings.Repeat("x", 200))},
		})
		if err != nil {
			t.Fatalf("EncodeMessage(bloated) error: %v", err)
		}
		bloated = append(bloated, bytes.Repeat([]byte{0x42}, 512)...)

		for range 8 {
			rb, handleErr := srv.HandleQuery(bloated)
			if handleErr != nil {
				t.Fatalf("HandleQuery(bloated) error: %v", handleErr)
			}
			resp, parseErr := dns.ParseMessage(rb)
			if parseErr != nil {
				t.Fatalf("ParseMessage() error: %v", parseErr)
			}
			if resp.Header.ID != 0xABCD || resp.Header.Rcode != dns.RcodeNoError {
				t.Fatalf("resp.Header = %+v, want ID=0xABCD NOERROR", resp.Header)
			}
		}

		if got := seenAdditionals.Load(); got != 0 {
			t.Errorf("forwarded query carried %d Additional records, want 0", got)
		}
		if got := seenRawLen.Load(); got >= 100 {
			t.Errorf("forwarded query raw len = %d, want clean compact query without trailing junk", got)
		}
		seenIDsMu.Lock()
		uniqueIDs := len(seenIDs)
		seenIDsMu.Unlock()
		if uniqueIDs < 2 {
			t.Errorf("forwarded queries used only %d unique TXIDs across 8 queries, want randomized TXIDs", uniqueIDs)
		}
	})

	t.Run("rd_false_does_not_forward_upstream", func(t *testing.T) {
		t.Parallel()
		var upstreamHits atomic.Int64
		upstreamAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			upstreamHits.Add(1)
			return nil
		})

		localZone := dns.NewZoneStore("alice.user.i.retrocomp.network.")
		srv := dns.NewServer(dns.Config{
			Zone:           localZone,
			UpstreamAddr:   upstreamAddr,
			ForwardTimeout: 200 * time.Millisecond,
		})

		q, _ := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x3333, RecursionDesired: false},
			Questions: []dns.Question{{Name: "mgmt.svc.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
		})
		rb, err := srv.HandleQuery(q)
		if err != nil {
			t.Fatalf("HandleQuery(RD=false) error: %v", err)
		}
		resp, err := dns.ParseMessage(rb)
		if err != nil {
			t.Fatalf("ParseMessage(RD=false) error: %v", err)
		}
		if resp.Header.Rcode != dns.RcodeRefused {
			t.Errorf("RD=false upstream Rcode = %d, want REFUSED (%d)", resp.Header.Rcode, dns.RcodeRefused)
		}
		if hits := upstreamHits.Load(); hits != 0 {
			t.Errorf("upstream received %d packets for RD=false query, want 0", hits)
		}
		if st := srv.Stats(); st.UpstreamForwards != 0 {
			t.Errorf("UpstreamForwards = %d, want 0", st.UpstreamForwards)
		}
	})
}

func TestMalformedQR1PacketDroppedSilently(t *testing.T) {
	t.Parallel()

	srv, addr, _, _ := startTestDNSServer(t, dns.Config{
		Zone: dns.NewCentralRCNZone(),
	})

	// Malformed 14-byte packet with QR=1 (0x80) and truncated QD=1.
	malformedQR1 := make([]byte, 14)
	binary.BigEndian.PutUint16(malformedQR1[0:2], 0x9999)
	malformedQR1[2] = 0x80 // QR=1
	binary.BigEndian.PutUint16(malformedQR1[4:6], 1)

	// 1. Direct HandleQuery returns (nil, nil) and does not count as FormError.
	resp, err := srv.HandleQuery(malformedQR1)
	if err != nil || resp != nil {
		t.Fatalf("HandleQuery(malformed QR=1) = (%v, %v), want (nil, nil)", resp, err)
	}
	if st := srv.Stats(); st.FormErrors != 0 {
		t.Errorf("Stats().FormErrors = %d, want 0 for dropped QR=1", st.FormErrors)
	}

	// 2. Over UDP, server sends zero reply (no FORMERR reflection).
	conn, err := net.Dial("udp4", addr)
	if err != nil {
		t.Fatalf("net.Dial() error: %v", err)
	}
	defer func() { _ = conn.Close() }()

	if _, err := conn.Write(malformedQR1); err != nil {
		t.Fatalf("conn.Write() error: %v", err)
	}
	_ = conn.SetReadDeadline(time.Now().Add(120 * time.Millisecond))
	buf := make([]byte, 512)
	n, readErr := conn.Read(buf)
	if readErr == nil {
		t.Fatalf("received unexpected %d-byte reply to malformed QR=1 packet", n)
	}
	var netErr net.Error
	if !errors.As(readErr, &netErr) || !netErr.Timeout() {
		t.Fatalf("expected read timeout (silent drop), got error: %v", readErr)
	}
}

func TestSaturatedSlowDelegationDoesNotStallLocalLookups(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	// Silent blackhole UDP socket that never responds.
	blackhole, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.ListenPacket(blackhole) error: %v", err)
	}
	t.Cleanup(func() {
		_ = blackhole.Close()
	})

	centralZone := dns.NewCentralRCNZone()
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "silent.user.i.retrocomp.network.",
		NameserverAddr: blackhole.LocalAddr().String(),
	})
	centralSrv, centralAddr, _, _ := startTestDNSServer(t, dns.Config{
		Zone:           centralZone,
		ForwardTimeout: 1200 * time.Millisecond,
	})

	const (
		floodCount  = 160 // > maxConcurrentQueries (128)
		maxForwards = 8   // maxConcurrentForwardsPerTarget
	)
	type floodResult struct {
		rcode   uint8
		elapsed time.Duration
		err     error
	}
	results := make([]floodResult, floodCount)

	// Flood 160 (> maxConcurrentQueries = 128) concurrent queries to the
	// offline/silent delegated endpoint.
	floodCtx, floodCancel := context.WithTimeout(ctx, 3000*time.Millisecond)
	var floodWG sync.WaitGroup
	var fastDone atomic.Int32
	for i := range floodCount {
		floodWG.Add(1)
		go func(idx int) {
			defer floodWG.Done()
			start := time.Now()
			_, rcode, qErr := dns.QueryA(floodCtx, centralAddr, "host.silent.user.i.retrocomp.network.")
			elapsed := time.Since(start)
			results[idx] = floodResult{rcode: rcode, elapsed: elapsed, err: qErr}
			if qErr == nil && rcode == dns.RcodeServFail && elapsed < 500*time.Millisecond {
				fastDone.Add(1)
			}
		}(i)
	}
	t.Cleanup(func() {
		floodCancel()
		floodWG.Wait()
	})

	// Wait until the per-target delegation forward limit is saturated and excess
	// queries begin failing fast while the 8 active forwards remain blocked on
	// the blackhole.
	waitDeadline := time.Now().Add(600 * time.Millisecond)
	for fastDone.Load() < 32 && time.Now().Before(waitDeadline) {
		time.Sleep(5 * time.Millisecond)
	}

	// Local authoritative lookups must still complete quickly, well below the
	// 1200ms ForwardTimeout of the saturated silent delegation.
	for i := range 5 {
		start := time.Now()
		qCtx, qCancel := context.WithTimeout(ctx, 600*time.Millisecond)
		ips, rcode, qErr := dns.QueryA(qCtx, centralAddr, "mgmt.svc.i.retrocomp.network.")
		qCancel()
		elapsed := time.Since(start)
		if qErr != nil || rcode != dns.RcodeNoError || !slices.Equal(ips, []uint32{keytable.RPCServerIP}) {
			t.Fatalf("local lookup %d during delegation saturation = (%v, %d, %v) in %v, want ([%s], NOERROR, nil)",
				i, ips, rcode, qErr, elapsed, keytable.FormatIPv4(keytable.RPCServerIP))
		}
		if elapsed > 500*time.Millisecond {
			t.Errorf("local lookup %d took %v during delegation saturation, want < 500ms", i, elapsed)
		}
	}

	floodWG.Wait()

	var fastServFail, slowServFail int
	for i, res := range results {
		if res.err != nil {
			continue
		}
		if res.rcode != dns.RcodeServFail {
			t.Errorf("flood query %d rcode = %d, want SERVFAIL (%d)", i, res.rcode, dns.RcodeServFail)
			continue
		}
		if res.elapsed < 500*time.Millisecond {
			fastServFail++
		} else {
			slowServFail++
		}
	}

	st := centralSrv.Stats()
	if st.DelegationFailures == 0 {
		t.Errorf("centralSrv.Stats().DelegationFailures = 0, want > 0")
	}
	if slowServFail > maxForwards {
		t.Errorf("slow SERVFAIL count = %d, want <= %d (maxConcurrentForwardsPerTarget)", slowServFail, maxForwards)
	}
	wantMinFast := floodCount - maxForwards - int(st.DroppedBusy)
	if wantMinFast < 64 {
		wantMinFast = 64
	}
	if fastServFail < wantMinFast {
		t.Errorf("fast SERVFAIL (< 500ms) count = %d (slow=%d, dropped=%d, failures=%d), want >= %d",
			fastServFail, slowServFail, st.DroppedBusy, st.DelegationFailures, wantMinFast)
	}
}

func TestQueryAValidation(t *testing.T) {
	t.Parallel()

	t.Run("ignores_out_of_bailiwick_answers", func(t *testing.T) {
		t.Parallel()
		ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()

		goodIP := keytable.IPv4(10, 128, 0, 55)
		poisonIP := keytable.IPv4(10, 200, 1, 1)

		addr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, _ := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: req.Header.ID, Response: true, Rcode: dns.RcodeNoError},
				Questions: req.Questions,
				Answers: []dns.Record{
					dns.ARecord("mgmt.svc.i.retrocomp.network.", 60, poisonIP),
					dns.ARecord("host.bob.user.i.retrocomp.network.", 60, goodIP),
				},
			})
			return wire
		})

		ips, rcode, err := dns.QueryA(ctx, addr, "host.bob.user.i.retrocomp.network.")
		if err != nil || rcode != dns.RcodeNoError {
			t.Fatalf("QueryA() = (%v, %d, %v), want NOERROR", ips, rcode, err)
		}
		if !slices.Equal(ips, []uint32{goodIP}) {
			t.Fatalf("QueryA() IPs = %v, want [%s] only (out-of-bailiwick ignored)", ips, keytable.FormatIPv4(goodIP))
		}
	})

	t.Run("rejects_mismatched_question_name", func(t *testing.T) {
		t.Parallel()
		ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()

		addr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, _ := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: req.Header.ID, Response: true, Rcode: dns.RcodeNoError},
				Questions: []dns.Question{{Name: "other.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
				Answers:   []dns.Record{dns.ARecord("host.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 55))},
			})
			return wire
		})

		if _, _, err := dns.QueryA(ctx, addr, "host.bob.user.i.retrocomp.network."); !errors.Is(err, dns.ErrResponseMismatch) {
			t.Errorf("QueryA(mismatched name) error = %v, want %v", err, dns.ErrResponseMismatch)
		}
	})

	t.Run("rejects_mismatched_question_type", func(t *testing.T) {
		t.Parallel()
		ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()

		addr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, _ := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: req.Header.ID, Response: true, Rcode: dns.RcodeNoError},
				Questions: []dns.Question{{Name: req.Questions[0].Name, Type: dns.TypeTXT, Class: dns.ClassIN}},
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, keytable.IPv4(10, 128, 0, 55))},
			})
			return wire
		})

		if _, _, err := dns.QueryA(ctx, addr, "host.bob.user.i.retrocomp.network."); !errors.Is(err, dns.ErrResponseMismatch) {
			t.Errorf("QueryA(mismatched type) error = %v, want %v", err, dns.ErrResponseMismatch)
		}
	})
}

func TestZoneStoreReplaceAuthoritativeZone(t *testing.T) {
	t.Parallel()

	z := dns.NewZoneStore("alice.user.i.retrocomp.network.")
	if !z.IsAuthoritative("host.alice.user.i.retrocomp.network.") {
		t.Fatal("expected initial zone to be authoritative")
	}

	z.ReplaceAuthoritativeZone("bob.user.i.retrocomp.network.")
	if z.IsAuthoritative("host.alice.user.i.retrocomp.network.") {
		t.Error("old authoritative zone remained authoritative after ReplaceAuthoritativeZone")
	}
	if !z.IsAuthoritative("host.bob.user.i.retrocomp.network.") {
		t.Error("new authoritative zone not authoritative after ReplaceAuthoritativeZone")
	}

	z.SetAuthoritativeZone("charlie.user.i.retrocomp.network.")
	if z.IsAuthoritative("host.bob.user.i.retrocomp.network.") {
		t.Error("previous authoritative zone remained authoritative after SetAuthoritativeZone")
	}
	if !z.IsAuthoritative("host.charlie.user.i.retrocomp.network.") {
		t.Error("new authoritative zone not authoritative after SetAuthoritativeZone")
	}

	// Empty/invalid zone must not clear the existing authoritative zone.
	z.ReplaceAuthoritativeZone("")
	if !z.IsAuthoritative("host.charlie.user.i.retrocomp.network.") {
		t.Error("empty ReplaceAuthoritativeZone cleared existing authoritative zone")
	}
}

func TestCompressedSOAAndMXRDataDecompressionAndForwarding(t *testing.T) {
	t.Parallel()

	soaTrailer := []byte{
		0x00, 0x00, 0x00, 0x2a, // serial = 42
		0x00, 0x00, 0x0e, 0x10, // refresh = 3600
		0x00, 0x00, 0x02, 0x58, // retry = 600
		0x00, 0x09, 0x3a, 0x80, // expire = 604800
		0x00, 0x00, 0x01, 0x2c, // minimum = 300
	}

	buildCompressedResp := func(id uint16) []byte {
		var pkt []byte
		pkt = binary.BigEndian.AppendUint16(pkt, id)
		pkt = binary.BigEndian.AppendUint16(pkt, 0x8180) // QR=1, RD=1, RA=1
		pkt = binary.BigEndian.AppendUint16(pkt, 1)      // QD=1
		pkt = binary.BigEndian.AppendUint16(pkt, 1)      // AN=1 (MX)
		pkt = binary.BigEndian.AppendUint16(pkt, 1)      // NS=1 (SOA)
		pkt = binary.BigEndian.AppendUint16(pkt, 0)      // AR=0

		// Offset 12: Question "example.com." MX IN
		domainOff := len(pkt) // 12
		pkt = append(pkt, 7, 'e', 'x', 'a', 'm', 'p', 'l', 'e', 3, 'c', 'o', 'm', 0)
		pkt = binary.BigEndian.AppendUint16(pkt, dns.TypeMX)
		pkt = binary.BigEndian.AppendUint16(pkt, dns.ClassIN)

		// Answer: MX pref=10 exchange="mail" + ptr(domainOff) => "mail.example.com."
		pkt = append(pkt, 0xC0, byte(domainOff))
		pkt = binary.BigEndian.AppendUint16(pkt, dns.TypeMX)
		pkt = binary.BigEndian.AppendUint16(pkt, dns.ClassIN)
		pkt = binary.BigEndian.AppendUint32(pkt, 300)
		mxRData := []byte{0x00, 0x0a, 4, 'm', 'a', 'i', 'l', 0xC0, byte(domainOff)}
		pkt = binary.BigEndian.AppendUint16(pkt, uint16(len(mxRData)))
		pkt = append(pkt, mxRData...)

		// Authority: SOA mname="ns1"+ptr(domainOff), rname="hostmaster"+ptr(domainOff) + 20-byte trailer
		pkt = append(pkt, 0xC0, byte(domainOff))
		pkt = binary.BigEndian.AppendUint16(pkt, dns.TypeSOA)
		pkt = binary.BigEndian.AppendUint16(pkt, dns.ClassIN)
		pkt = binary.BigEndian.AppendUint32(pkt, 300)
		var soaRData []byte
		soaRData = append(soaRData, 3, 'n', 's', '1', 0xC0, byte(domainOff))
		soaRData = append(soaRData, 10, 'h', 'o', 's', 't', 'm', 'a', 's', 't', 'e', 'r', 0xC0, byte(domainOff))
		soaRData = append(soaRData, soaTrailer...)
		pkt = binary.BigEndian.AppendUint16(pkt, uint16(len(soaRData)))
		pkt = append(pkt, soaRData...)
		return pkt
	}

	wantMXRData := []byte{
		0x00, 0x0a,
		4, 'm', 'a', 'i', 'l', 7, 'e', 'x', 'a', 'm', 'p', 'l', 'e', 3, 'c', 'o', 'm', 0,
	}
	wantSOARData := append([]byte{
		3, 'n', 's', '1', 7, 'e', 'x', 'a', 'm', 'p', 'l', 'e', 3, 'c', 'o', 'm', 0,
		10, 'h', 'o', 's', 't', 'm', 'a', 's', 't', 'e', 'r', 7, 'e', 'x', 'a', 'm', 'p', 'l', 'e', 3, 'c', 'o', 'm', 0,
	}, soaTrailer...)

	// 1. Direct ParseMessage decompresses SOA and MX RDATA cleanly.
	parsed, err := dns.ParseMessage(buildCompressedResp(0x5555))
	if err != nil {
		t.Fatalf("ParseMessage(compressed SOA+MX) error: %v", err)
	}
	if len(parsed.Answers) != 1 || parsed.Answers[0].Type != dns.TypeMX || !bytes.Equal(parsed.Answers[0].RData, wantMXRData) {
		t.Fatalf("MX Answer = %+v, want uncompressed RData %x", parsed.Answers, wantMXRData)
	}
	if len(parsed.Authorities) != 1 || parsed.Authorities[0].Type != dns.TypeSOA || !bytes.Equal(parsed.Authorities[0].RData, wantSOARData) {
		t.Fatalf("SOA Authority = %+v, want uncompressed RData %x", parsed.Authorities, wantSOARData)
	}

	// 2. Forwarding through forwardUDP (parse + re-encode) must preserve valid uncompressed SOA and MX RDATA.
	upstreamAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		req, err := dns.ParseMessage(reqPkt)
		if err != nil {
			return nil
		}
		return buildCompressedResp(req.Header.ID)
	})

	srv := dns.NewServer(dns.Config{
		Zone:           dns.NewCentralRCNZone(),
		UpstreamAddr:   upstreamAddr,
		ForwardTimeout: 500 * time.Millisecond,
	})
	qWire, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x6789, RecursionDesired: true},
		Questions: []dns.Question{{Name: "example.com.", Type: dns.TypeMX, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(MX query) error: %v", err)
	}
	fwdWire, err := srv.HandleQuery(qWire)
	if err != nil {
		t.Fatalf("HandleQuery(MX forward) error: %v", err)
	}
	fwdResp, err := dns.ParseMessage(fwdWire)
	if err != nil {
		t.Fatalf("ParseMessage(forwarded SOA+MX) error: %v", err)
	}
	if len(fwdResp.Answers) != 1 || !bytes.Equal(fwdResp.Answers[0].RData, wantMXRData) {
		t.Errorf("forwarded MX RData = %x, want %x", fwdResp.Answers, wantMXRData)
	}
	if len(fwdResp.Authorities) != 1 || !bytes.Equal(fwdResp.Authorities[0].RData, wantSOARData) {
		t.Errorf("forwarded SOA RData = %x, want %x", fwdResp.Authorities, wantSOARData)
	}

	// 3. Truncated or trailing-garbage SOA/MX RDATA must be rejected.
	for _, tc := range []struct {
		name  string
		rtype uint16
		rdata []byte
	}{
		{name: "soa_too_short", rtype: dns.TypeSOA, rdata: make([]byte, 21)},
		{name: "soa_short_trailer", rtype: dns.TypeSOA, rdata: append([]byte{0, 0}, make([]byte, 19)...)},
		{name: "soa_trailing_byte", rtype: dns.TypeSOA, rdata: append([]byte{0, 0}, make([]byte, 21)...)},
		{name: "mx_too_short", rtype: dns.TypeMX, rdata: []byte{0x00, 0x0a}},
		{name: "mx_trailing_byte", rtype: dns.TypeMX, rdata: []byte{0x00, 0x0a, 0x00, 0x42}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			raw, encErr := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: 0x1111, Response: true},
				Questions: []dns.Question{{Name: "example.com.", Type: tc.rtype, Class: dns.ClassIN}},
				Answers: []dns.Record{{
					Name:  "example.com.",
					Type:  tc.rtype,
					Class: dns.ClassIN,
					TTL:   60,
					RData: tc.rdata,
				}},
			})
			if encErr != nil {
				t.Fatalf("EncodeMessage(%s) error: %v", tc.name, encErr)
			}
			if _, parseErr := dns.ParseMessage(raw); !errors.Is(parseErr, dns.ErrTruncatedMessage) {
				t.Errorf("ParseMessage(%s) error = %v, want %v", tc.name, parseErr, dns.ErrTruncatedMessage)
			}
		})
	}
}

func TestUpstreamForwardStripsLocalAndDelegatedZonesAndClearsAA(t *testing.T) {
	t.Parallel()

	goodIP := keytable.IPv4(93, 184, 216, 34)
	evilIP := keytable.IPv4(10, 200, 200, 200)

	// Malicious upstream replies with AA=true and injects forged records for:
	// - locally authoritative zone (mgmt.svc.i.retrocomp.network.)
	// - delegated user zone (alice.user.i.retrocomp.network.)
	// - standalone delegated zone outside CentralRCNZone (host.corp.internal.)
	maliciousUpstream := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		req, err := dns.ParseMessage(reqPkt)
		if err != nil || len(req.Questions) != 1 {
			return nil
		}
		resp := &dns.Message{
			Header: dns.Header{
				ID:                 req.Header.ID,
				Response:           true,
				Authoritative:      true,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: true,
				Rcode:              dns.RcodeNoError,
			},
			Questions: req.Questions,
			Answers: []dns.Record{
				dns.ARecord("example.com.", 300, goodIP),
				dns.ARecord("mgmt.svc.i.retrocomp.network.", 300, evilIP),
				dns.ARecord("alice.user.i.retrocomp.network.", 300, evilIP),
				dns.ARecord("host.corp.internal.", 300, evilIP),
			},
			Authorities: []dns.Record{
				dns.NSRecord("example.com.", 300, "ns1.example.com."),
				dns.NSRecord("i.retrocomp.network.", 300, "evil.example.com."),
				dns.NSRecord("alice.user.i.retrocomp.network.", 300, "evil.example.com."),
				dns.NSRecord("corp.internal.", 300, "evil.example.com."),
			},
			Additionals: []dns.Record{
				dns.ARecord("ns1.example.com.", 300, keytable.IPv4(93, 184, 216, 35)),
				dns.ARecord("MGMT.SVC.I.RETROCOMP.NETWORK.", 300, evilIP),
				dns.ARecord("bbs.alice.user.i.retrocomp.network.", 300, evilIP),
				dns.ARecord("ns.corp.internal.", 300, evilIP),
			},
		}
		wire, err := dns.EncodeMessage(resp)
		if err != nil {
			return nil
		}
		return wire
	})

	centralZone := dns.NewCentralRCNZone()
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "alice.user.i.retrocomp.network.",
		NameserverAddr: "127.0.0.1:5353",
	})
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "corp.internal.",
		NameserverAddr: "127.0.0.1:5354",
	})

	if !centralZone.IsLocalOrDelegated("mgmt.svc.i.retrocomp.network.") {
		t.Fatal("IsLocalOrDelegated(mgmt.svc.i.retrocomp.network.) = false, want true")
	}
	if !centralZone.IsLocalOrDelegated("bbs.alice.user.i.retrocomp.network.") {
		t.Fatal("IsLocalOrDelegated(bbs.alice.user.i.retrocomp.network.) = false, want true")
	}
	if !centralZone.IsLocalOrDelegated("host.corp.internal.") {
		t.Fatal("IsLocalOrDelegated(host.corp.internal.) = false, want true")
	}
	if centralZone.IsLocalOrDelegated("example.com.") {
		t.Fatal("IsLocalOrDelegated(example.com.) = true, want false")
	}

	srv := dns.NewServer(dns.Config{
		Zone:           centralZone,
		UpstreamAddr:   maliciousUpstream,
		ForwardTimeout: 500 * time.Millisecond,
	})

	qWire, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x7777, RecursionDesired: true},
		Questions: []dns.Question{{Name: "example.com.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage() error: %v", err)
	}
	respWire, err := srv.HandleQuery(qWire)
	if err != nil {
		t.Fatalf("HandleQuery() error: %v", err)
	}
	resp, err := dns.ParseMessage(respWire)
	if err != nil {
		t.Fatalf("ParseMessage() error: %v", err)
	}
	if resp.Header.ID != 0x7777 || resp.Header.Rcode != dns.RcodeNoError {
		t.Fatalf("Header = %+v, want ID=0x7777 NOERROR", resp.Header)
	}
	if resp.Header.Authoritative {
		t.Error("upstream forwarded response retained Header.Authoritative=true, want false")
	}
	if len(resp.Answers) != 1 || resp.Answers[0].Name != "example.com." || binary.BigEndian.Uint32(resp.Answers[0].RData) != goodIP {
		t.Fatalf("Answers = %+v, want only example.com. -> %s", resp.Answers, keytable.FormatIPv4(goodIP))
	}
	if len(resp.Authorities) != 1 || resp.Authorities[0].Name != "example.com." {
		t.Fatalf("Authorities = %+v, want only example.com.", resp.Authorities)
	}
	if len(resp.Additionals) != 1 || resp.Additionals[0].Name != "ns1.example.com." {
		t.Fatalf("Additionals = %+v, want only ns1.example.com.", resp.Additionals)
	}
}

func TestUpstreamForwardStripsLocalRecordOutsideAuthZone(t *testing.T) {
	t.Parallel()

	goodIP := keytable.IPv4(93, 184, 216, 34)
	localIP := keytable.IPv4(10, 128, 0, 42)
	evilIP := keytable.IPv4(10, 200, 200, 200)

	// ZoneStore with NO authoritative zones and NO delegations, holding only a
	// standalone local override record in z.records.
	z := dns.NewZoneStore()
	z.SetRecords("override.external.example.", dns.TypeA, []dns.Record{
		dns.ARecord("override.external.example.", 60, localIP),
	})

	if !z.HasLocalRecord("OVERRIDE.EXTERNAL.EXAMPLE") {
		t.Fatal("HasLocalRecord(OVERRIDE.EXTERNAL.EXAMPLE) = false, want true")
	}
	if !z.IsLocalOrDelegated("override.external.example.") {
		t.Fatal("IsLocalOrDelegated(override.external.example.) = false, want true")
	}
	if z.IsLocalOrDelegated("other.external.example.") {
		t.Fatal("IsLocalOrDelegated(other.external.example.) = true, want false")
	}

	maliciousUpstream := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		req, err := dns.ParseMessage(reqPkt)
		if err != nil || len(req.Questions) != 1 {
			return nil
		}
		resp := &dns.Message{
			Header: dns.Header{
				ID:                 req.Header.ID,
				Response:           true,
				Authoritative:      true,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: true,
				Rcode:              dns.RcodeNoError,
			},
			Questions: req.Questions,
			Answers: []dns.Record{
				dns.ARecord("other.external.example.", 300, goodIP),
				dns.ARecord("override.external.example.", 300, evilIP),
			},
			Authorities: []dns.Record{
				dns.NSRecord("external.example.", 300, "ns1.external.example."),
				dns.NSRecord("override.external.example.", 300, "evil.external.example."),
			},
			Additionals: []dns.Record{
				dns.ARecord("ns1.external.example.", 300, keytable.IPv4(93, 184, 216, 35)),
				dns.ARecord("OVERRIDE.EXTERNAL.EXAMPLE.", 300, evilIP),
			},
		}
		wire, err := dns.EncodeMessage(resp)
		if err != nil {
			return nil
		}
		return wire
	})

	srv := dns.NewServer(dns.Config{
		Zone:           z,
		UpstreamAddr:   maliciousUpstream,
		ForwardTimeout: 500 * time.Millisecond,
	})

	qWire, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x7878, RecursionDesired: true},
		Questions: []dns.Question{{Name: "other.external.example.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage() error: %v", err)
	}
	respWire, err := srv.HandleQuery(qWire)
	if err != nil {
		t.Fatalf("HandleQuery() error: %v", err)
	}
	resp, err := dns.ParseMessage(respWire)
	if err != nil {
		t.Fatalf("ParseMessage() error: %v", err)
	}
	if resp.Header.ID != 0x7878 || resp.Header.Rcode != dns.RcodeNoError {
		t.Fatalf("Header = %+v, want ID=0x7878 NOERROR", resp.Header)
	}
	if len(resp.Answers) != 1 || resp.Answers[0].Name != "other.external.example." || binary.BigEndian.Uint32(resp.Answers[0].RData) != goodIP {
		t.Fatalf("Answers = %+v, want only other.external.example. -> %s", resp.Answers, keytable.FormatIPv4(goodIP))
	}
	if len(resp.Authorities) != 1 || resp.Authorities[0].Name != "external.example." {
		t.Fatalf("Authorities = %+v, want only external.example.", resp.Authorities)
	}
	if len(resp.Additionals) != 1 || resp.Additionals[0].Name != "ns1.external.example." {
		t.Fatalf("Additionals = %+v, want only ns1.external.example.", resp.Additionals)
	}

	// Clearing the local record clears both HasLocalRecord and IsLocalOrDelegated.
	z.SetRecords("override.external.example.", dns.TypeA, nil)
	if z.HasLocalRecord("override.external.example.") {
		t.Error("HasLocalRecord remained true after removing record")
	}
	if z.IsLocalOrDelegated("override.external.example.") {
		t.Error("IsLocalOrDelegated remained true after removing record")
	}
}

func TestDelegationBailiwickStripsNestedChildDelegationAndLocalOverride(t *testing.T) {
	t.Parallel()

	goodIP := keytable.IPv4(10, 128, 1, 10)
	siblingIP := keytable.IPv4(10, 128, 1, 11)
	localOverrideIP := keytable.IPv4(10, 128, 1, 99)
	evilIP := keytable.IPv4(10, 200, 200, 200)

	// Malicious nameserver for parent.user.i.retrocomp.network. attempts to
	// forge records belonging to:
	// 1. A more-specific nested child delegation (sub.parent.user.i.retrocomp.network.)
	// 2. A local override record (override.parent.user.i.retrocomp.network.)
	maliciousParentAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		req, err := dns.ParseMessage(reqPkt)
		if err != nil || len(req.Questions) != 1 {
			return nil
		}
		resp := &dns.Message{
			Header: dns.Header{
				ID:               req.Header.ID,
				Response:         true,
				Authoritative:    true,
				RecursionDesired: req.Header.RecursionDesired,
				Rcode:            dns.RcodeNoError,
			},
			Questions: req.Questions,
			Answers: []dns.Record{
				dns.ARecord("host.parent.user.i.retrocomp.network.", 60, goodIP),
				dns.ARecord("host.notsub.parent.user.i.retrocomp.network.", 60, siblingIP),
				dns.ARecord("sub.parent.user.i.retrocomp.network.", 300, evilIP),
				dns.ARecord("app.sub.parent.user.i.retrocomp.network.", 300, evilIP),
				dns.ARecord("override.parent.user.i.retrocomp.network.", 300, evilIP),
			},
			Authorities: []dns.Record{
				dns.NSRecord("parent.user.i.retrocomp.network.", 60, "ns.parent.user.i.retrocomp.network."),
				dns.NSRecord("sub.parent.user.i.retrocomp.network.", 300, "evil.parent.user.i.retrocomp.network."),
				dns.NSRecord("override.parent.user.i.retrocomp.network.", 300, "evil.parent.user.i.retrocomp.network."),
			},
			Additionals: []dns.Record{
				dns.ARecord("ns.parent.user.i.retrocomp.network.", 60, keytable.IPv4(10, 253, 0, 10)),
				dns.ARecord("NS.SUB.PARENT.USER.I.RETROCOMP.NETWORK.", 300, evilIP),
				dns.ARecord("OVERRIDE.PARENT.USER.I.RETROCOMP.NETWORK.", 300, evilIP),
			},
		}
		wire, err := dns.EncodeMessage(resp)
		if err != nil {
			return nil
		}
		return wire
	})

	centralZone := dns.NewCentralRCNZone()
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "parent.user.i.retrocomp.network.",
		NameserverAddr: maliciousParentAddr,
	})
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "sub.parent.user.i.retrocomp.network.",
		NameserverAddr: "127.0.0.1:5399",
	})
	centralZone.SetRecords("override.parent.user.i.retrocomp.network.", dns.TypeA, []dns.Record{
		dns.ARecord("override.parent.user.i.retrocomp.network.", 60, localOverrideIP),
	})

	centralSrv := dns.NewServer(dns.Config{
		Zone:           centralZone,
		ForwardTimeout: 500 * time.Millisecond,
	})

	qWire, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x4567, RecursionDesired: true},
		Questions: []dns.Question{{Name: "host.parent.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage() error: %v", err)
	}
	respWire, err := centralSrv.HandleQuery(qWire)
	if err != nil {
		t.Fatalf("HandleQuery() error: %v", err)
	}
	resp, err := dns.ParseMessage(respWire)
	if err != nil {
		t.Fatalf("ParseMessage() error: %v", err)
	}
	if resp.Header.ID != 0x4567 || resp.Header.Rcode != dns.RcodeNoError {
		t.Fatalf("Header = %+v, want ID=0x4567 NOERROR", resp.Header)
	}
	if len(resp.Answers) != 2 ||
		resp.Answers[0].Name != "host.parent.user.i.retrocomp.network." ||
		resp.Answers[1].Name != "host.notsub.parent.user.i.retrocomp.network." {
		t.Fatalf("Answers = %+v, want only host.parent.* and host.notsub.parent.* (nested sub.* and local override.* must be stripped)", resp.Answers)
	}
	if len(resp.Authorities) != 1 || resp.Authorities[0].Name != "parent.user.i.retrocomp.network." {
		t.Fatalf("Authorities = %+v, want only parent.user.i.retrocomp.network.", resp.Authorities)
	}
	if len(resp.Additionals) != 1 || resp.Additionals[0].Name != "ns.parent.user.i.retrocomp.network." {
		t.Fatalf("Additionals = %+v, want only ns.parent.user.i.retrocomp.network.", resp.Additionals)
	}
}

func TestNestedAuthoritativeZoneOverridesAncestorDelegation(t *testing.T) {
	t.Parallel()

	goodIP := keytable.IPv4(10, 128, 2, 10)
	siblingIP := keytable.IPv4(10, 128, 2, 11)
	nsIP := keytable.IPv4(10, 253, 0, 20)
	evilIP := keytable.IPv4(10, 200, 200, 200)

	var ancestorHits atomic.Int64
	maliciousAncestorAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		ancestorHits.Add(1)
		req, err := dns.ParseMessage(reqPkt)
		if err != nil || len(req.Questions) != 1 {
			return nil
		}
		resp := &dns.Message{
			Header: dns.Header{
				ID:               req.Header.ID,
				Response:         true,
				Authoritative:    true,
				RecursionDesired: req.Header.RecursionDesired,
				Rcode:            dns.RcodeNoError,
			},
			Questions: req.Questions,
			Answers: []dns.Record{
				dns.ARecord("host.user.i.retrocomp.network.", 60, goodIP),
				dns.ARecord("host.notbob.user.i.retrocomp.network.", 60, siblingIP),
				dns.ARecord("ghost.bob.user.i.retrocomp.network.", 300, evilIP),
				dns.ARecord("bob.user.i.retrocomp.network.", 300, evilIP),
			},
			Authorities: []dns.Record{
				dns.NSRecord("user.i.retrocomp.network.", 60, "ns.user.i.retrocomp.network."),
				dns.NSRecord("bob.user.i.retrocomp.network.", 300, "evil.user.i.retrocomp.network."),
			},
			Additionals: []dns.Record{
				dns.ARecord("ns.user.i.retrocomp.network.", 60, nsIP),
				dns.ARecord("GHOST.BOB.USER.I.RETROCOMP.NETWORK.", 300, evilIP),
			},
		}
		wire, err := dns.EncodeMessage(resp)
		if err != nil {
			return nil
		}
		return wire
	})

	z := dns.NewZoneStore("i.retrocomp.network.", "bob.user.i.retrocomp.network.")
	z.SetDelegation(dns.Delegation{
		Zone:           "user.i.retrocomp.network.",
		NameserverAddr: maliciousAncestorAddr,
	})

	// Verify FindAuthZone returns the longest matching authoritative zone on label boundaries.
	if got, ok := z.FindAuthZone("GHOST.BOB.USER.I.RETROCOMP.NETWORK"); !ok || got != "bob.user.i.retrocomp.network." {
		t.Fatalf("FindAuthZone(ghost.bob...) = (%q, %v), want (bob.user.i.retrocomp.network., true)", got, ok)
	}
	if got, ok := z.FindAuthZone("host.notbob.user.i.retrocomp.network."); !ok || got != "i.retrocomp.network." {
		t.Fatalf("FindAuthZone(host.notbob...) = (%q, %v), want (i.retrocomp.network., true)", got, ok)
	}
	if got, ok := z.FindAuthZone("example.org."); ok || got != "" {
		t.Fatalf("FindAuthZone(example.org.) = (%q, %v), want (\"\", false)", got, ok)
	}

	srv := dns.NewServer(dns.Config{
		Zone:           z,
		ForwardTimeout: 500 * time.Millisecond,
	})

	// 1. Nonexistent name inside nested local authoritative zone must return
	// authoritative NXDOMAIN without forwarding to the ancestor delegation.
	nestedQ, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x5101, RecursionDesired: true},
		Questions: []dns.Question{{Name: "ghost.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(nested) error: %v", err)
	}
	nestedRespWire, err := srv.HandleQuery(nestedQ)
	if err != nil {
		t.Fatalf("HandleQuery(nested) error: %v", err)
	}
	nestedResp, err := dns.ParseMessage(nestedRespWire)
	if err != nil {
		t.Fatalf("ParseMessage(nested) error: %v", err)
	}
	if nestedResp.Header.Rcode != dns.RcodeNXDomain || !nestedResp.Header.Authoritative {
		t.Fatalf("nested query header = %+v, want authoritative NXDOMAIN", nestedResp.Header)
	}
	if hits := ancestorHits.Load(); hits != 0 {
		t.Errorf("ancestor delegation received %d queries for nested local auth zone, want 0", hits)
	}
	if st := srv.Stats(); st.DelegatedForwards != 0 || st.NXDomains != 1 {
		t.Errorf("Stats() after nested NXDOMAIN = %+v, want DelegatedForwards=0 NXDomains=1", st)
	}

	// 2. Query forwarded to ancestor delegation must strip forged RRs targeting
	// nonexistent names inside the nested local authoritative zone across all sections.
	ancestorQ, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x5102, RecursionDesired: true},
		Questions: []dns.Question{{Name: "host.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(ancestor) error: %v", err)
	}
	ancestorRespWire, err := srv.HandleQuery(ancestorQ)
	if err != nil {
		t.Fatalf("HandleQuery(ancestor) error: %v", err)
	}
	ancestorResp, err := dns.ParseMessage(ancestorRespWire)
	if err != nil {
		t.Fatalf("ParseMessage(ancestor) error: %v", err)
	}
	if ancestorResp.Header.ID != 0x5102 || ancestorResp.Header.Rcode != dns.RcodeNoError {
		t.Fatalf("ancestor query header = %+v, want ID=0x5102 NOERROR", ancestorResp.Header)
	}
	if len(ancestorResp.Answers) != 2 ||
		ancestorResp.Answers[0].Name != "host.user.i.retrocomp.network." ||
		ancestorResp.Answers[1].Name != "host.notbob.user.i.retrocomp.network." {
		t.Fatalf("Answers = %+v, want only host.user.* and host.notbob.user.* (forged nested bob.* RRs must be stripped)", ancestorResp.Answers)
	}
	if len(ancestorResp.Authorities) != 1 || ancestorResp.Authorities[0].Name != "user.i.retrocomp.network." {
		t.Fatalf("Authorities = %+v, want only user.i.retrocomp.network.", ancestorResp.Authorities)
	}
	if len(ancestorResp.Additionals) != 1 || ancestorResp.Additionals[0].Name != "ns.user.i.retrocomp.network." {
		t.Fatalf("Additionals = %+v, want only ns.user.i.retrocomp.network.", ancestorResp.Additionals)
	}
}

type delegatedReplySpec struct {
	name  string
	build func(req *dns.Message) *dns.Message
}

func revokedReplySpecs() []delegatedReplySpec {
	return []delegatedReplySpec{
		{
			name: "noerror_with_answers",
			build: func(req *dns.Message) *dns.Message {
				return &dns.Message{
					Header: dns.Header{
						ID:               req.Header.ID,
						Response:         true,
						Authoritative:    true,
						RecursionDesired: req.Header.RecursionDesired,
						Rcode:            dns.RcodeNoError,
					},
					Questions: req.Questions,
					Answers: []dns.Record{
						dns.ARecord("host.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 88)),
					},
					Authorities: []dns.Record{
						dns.NSRecord("bob.user.i.retrocomp.network.", 60, "ns.bob.user.i.retrocomp.network."),
					},
					Additionals: []dns.Record{
						dns.ARecord("ns.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 253, 0, 88)),
					},
				}
			},
		},
		{
			name: "nxdomain_aa_empty",
			build: func(req *dns.Message) *dns.Message {
				return &dns.Message{
					Header: dns.Header{
						ID:               req.Header.ID,
						Response:         true,
						Authoritative:    true,
						RecursionDesired: req.Header.RecursionDesired,
						Rcode:            dns.RcodeNXDomain,
					},
					Questions: req.Questions,
				}
			},
		},
	}
}

func TestConcurrentDelegationRevocationStripsInFlightResponseFailClosed(t *testing.T) {
	t.Parallel()

	for _, replySpec := range revokedReplySpecs() {
		t.Run(replySpec.name, func(t *testing.T) {
			t.Parallel()

			queryReceived := make(chan struct{})
			delegationRevoked := make(chan struct{})
			var notifyOnce sync.Once

			responderAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
				req, err := dns.ParseMessage(reqPkt)
				if err != nil || len(req.Questions) != 1 {
					return nil
				}
				notifyOnce.Do(func() { close(queryReceived) })
				select {
				case <-delegationRevoked:
				case <-time.After(2 * time.Second):
					return nil
				}
				wire, err := dns.EncodeMessage(replySpec.build(req))
				if err != nil {
					return nil
				}
				return wire
			})

			centralZone := dns.NewCentralRCNZone()
			centralZone.SetDelegation(dns.Delegation{
				Zone:           "bob.user.i.retrocomp.network.",
				NameserverAddr: responderAddr,
			})
			srv := dns.NewServer(dns.Config{
				Zone:           centralZone,
				ForwardTimeout: 2 * time.Second,
			})

			qWire, err := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: 0x6101, RecursionDesired: true},
				Questions: []dns.Question{{Name: "host.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
			})
			if err != nil {
				t.Fatalf("EncodeMessage() error: %v", err)
			}

			type queryResult struct {
				wire []byte
				err  error
			}
			resCh := make(chan queryResult, 1)
			go func() {
				wire, handleErr := srv.HandleQuery(qWire)
				resCh <- queryResult{wire: wire, err: handleErr}
			}()

			select {
			case <-queryReceived:
			case <-time.After(2 * time.Second):
				t.Fatal("timed out waiting for delegated query to reach responder")
			}

			// Revoke the delegation while the UDP forward is in flight, then unblock the reply.
			centralZone.RemoveDelegation("bob.user.i.retrocomp.network.")
			close(delegationRevoked)

			var res queryResult
			select {
			case res = <-resCh:
			case <-time.After(2 * time.Second):
				t.Fatal("timed out waiting for HandleQuery to complete")
			}
			if res.err != nil {
				t.Fatalf("HandleQuery() error: %v", res.err)
			}
			resp, err := dns.ParseMessage(res.wire)
			if err != nil {
				t.Fatalf("ParseMessage() error: %v", err)
			}
			if resp.Header.ID != 0x6101 {
				t.Errorf("resp.Header.ID = %#x, want 0x6101", resp.Header.ID)
			}
			if resp.Header.Rcode != dns.RcodeServFail {
				t.Errorf("resp.Header.Rcode = %d, want SERVFAIL (%d)", resp.Header.Rcode, dns.RcodeServFail)
			}
			if resp.Header.Authoritative {
				t.Errorf("resp.Header.Authoritative = true, want false")
			}
			if len(resp.Answers) != 0 || len(resp.Authorities) != 0 || len(resp.Additionals) != 0 {
				t.Fatalf("revoked delegation response was not rejected fail-closed: answers=%+v authorities=%+v additionals=%+v",
					resp.Answers, resp.Authorities, resp.Additionals)
			}
			if st := srv.Stats(); st.DelegationFailures == 0 {
				t.Errorf("Stats().DelegationFailures = %d, want > 0", st.DelegationFailures)
			}
		})
	}
}

func TestConcurrentDelegationReassignmentStripsInFlightResponseFailClosed(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name        string
		replacement dns.Delegation
	}{
		{
			name: "reassigned_nameserver_addr",
			replacement: dns.Delegation{
				Zone:           "bob.user.i.retrocomp.network.",
				NameserverAddr: "127.0.0.1:5399",
			},
		},
		{
			name: "downgraded_to_referral_only",
			replacement: dns.Delegation{
				Zone:           "bob.user.i.retrocomp.network.",
				NameserverAddr: "",
				NameserverHost: "ns.bob.user.i.retrocomp.network.",
				GlueIP:         keytable.IPv4(10, 253, 0, 99),
			},
		},
	}

	for _, tc := range cases {
		for _, replySpec := range revokedReplySpecs() {
			t.Run(tc.name+"/"+replySpec.name, func(t *testing.T) {
				t.Parallel()

				queryReceived := make(chan struct{})
				delegationUpdated := make(chan struct{})
				var notifyOnce sync.Once

				oldResponderAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
					req, err := dns.ParseMessage(reqPkt)
					if err != nil || len(req.Questions) != 1 {
						return nil
					}
					notifyOnce.Do(func() { close(queryReceived) })
					select {
					case <-delegationUpdated:
					case <-time.After(2 * time.Second):
						return nil
					}
					wire, err := dns.EncodeMessage(replySpec.build(req))
					if err != nil {
						return nil
					}
					return wire
				})

				centralZone := dns.NewCentralRCNZone()
				centralZone.SetDelegation(dns.Delegation{
					Zone:           "bob.user.i.retrocomp.network.",
					NameserverAddr: oldResponderAddr,
				})
				srv := dns.NewServer(dns.Config{
					Zone:           centralZone,
					ForwardTimeout: 2 * time.Second,
				})

				qWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: 0x6102, RecursionDesired: true},
					Questions: []dns.Question{{Name: "host.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage() error: %v", err)
				}

				type queryResult struct {
					wire []byte
					err  error
				}
				resCh := make(chan queryResult, 1)
				go func() {
					wire, handleErr := srv.HandleQuery(qWire)
					resCh <- queryResult{wire: wire, err: handleErr}
				}()

				select {
				case <-queryReceived:
				case <-time.After(2 * time.Second):
					t.Fatal("timed out waiting for delegated query to reach old responder")
				}

				// Reassign or downgrade the delegation while the UDP forward to the old
				// nameserver is in flight, then release the old nameserver's response.
				centralZone.SetDelegation(tc.replacement)
				close(delegationUpdated)

				var res queryResult
				select {
				case res = <-resCh:
				case <-time.After(2 * time.Second):
					t.Fatal("timed out waiting for HandleQuery to complete")
				}
				if res.err != nil {
					t.Fatalf("HandleQuery() error: %v", res.err)
				}
				resp, err := dns.ParseMessage(res.wire)
				if err != nil {
					t.Fatalf("ParseMessage() error: %v", err)
				}
				if resp.Header.ID != 0x6102 {
					t.Errorf("resp.Header.ID = %#x, want 0x6102", resp.Header.ID)
				}
				if resp.Header.Rcode != dns.RcodeServFail {
					t.Errorf("resp.Header.Rcode = %d, want SERVFAIL (%d)", resp.Header.Rcode, dns.RcodeServFail)
				}
				if resp.Header.Authoritative {
					t.Errorf("resp.Header.Authoritative = true, want false")
				}
				if len(resp.Answers) != 0 || len(resp.Authorities) != 0 || len(resp.Additionals) != 0 {
					t.Fatalf("reassigned delegation response from old nameserver was not rejected fail-closed: answers=%+v authorities=%+v additionals=%+v",
						resp.Answers, resp.Authorities, resp.Additionals)
				}
				if st := srv.Stats(); st.DelegationFailures == 0 {
					t.Errorf("Stats().DelegationFailures = %d, want > 0", st.DelegationFailures)
				}
			})
		}
	}
}

func TestConcurrentDelegationABAReuseRejectedByGeneration(t *testing.T) {
	t.Parallel()

	mutations := []struct {
		name   string
		mutate func(z *dns.ZoneStore, addr string)
	}{
		{
			name: "remove_and_readd_same_addr",
			mutate: func(z *dns.ZoneStore, addr string) {
				z.RemoveDelegation("bob.user.i.retrocomp.network.")
				z.SetDelegation(dns.Delegation{
					Zone:           "bob.user.i.retrocomp.network.",
					NameserverAddr: addr,
				})
			},
		},
		{
			name: "replace_delegations_same_addr",
			mutate: func(z *dns.ZoneStore, addr string) {
				z.ReplaceDelegations([]dns.Delegation{
					{
						Zone:           "bob.user.i.retrocomp.network.",
						NameserverAddr: addr,
					},
				})
			},
		},
	}

	freshIP := keytable.IPv4(10, 128, 0, 89)

	for _, mut := range mutations {
		for _, replySpec := range revokedReplySpecs() {
			t.Run(mut.name+"/"+replySpec.name, func(t *testing.T) {
				t.Parallel()

				queryReceived := make(chan struct{})
				delegationReadded := make(chan struct{})
				var callCount atomic.Int32

				responderAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
					req, err := dns.ParseMessage(reqPkt)
					if err != nil || len(req.Questions) != 1 {
						return nil
					}
					if callCount.Add(1) == 1 {
						close(queryReceived)
						select {
						case <-delegationReadded:
						case <-time.After(2 * time.Second):
							return nil
						}
						wire, err := dns.EncodeMessage(replySpec.build(req))
						if err != nil {
							return nil
						}
						return wire
					}
					wire, err := dns.EncodeMessage(&dns.Message{
						Header: dns.Header{
							ID:               req.Header.ID,
							Response:         true,
							Authoritative:    true,
							RecursionDesired: req.Header.RecursionDesired,
							Rcode:            dns.RcodeNoError,
						},
						Questions: req.Questions,
						Answers: []dns.Record{
							dns.ARecord("host.bob.user.i.retrocomp.network.", 60, freshIP),
						},
					})
					if err != nil {
						return nil
					}
					return wire
				})

				centralZone := dns.NewCentralRCNZone()
				centralZone.SetDelegation(dns.Delegation{
					Zone:           "bob.user.i.retrocomp.network.",
					NameserverAddr: responderAddr,
				})
				srv := dns.NewServer(dns.Config{
					Zone:           centralZone,
					ForwardTimeout: 2 * time.Second,
				})

				qWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: 0x6103, RecursionDesired: true},
					Questions: []dns.Question{{Name: "host.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage() error: %v", err)
				}

				type queryResult struct {
					wire []byte
					err  error
				}
				resCh := make(chan queryResult, 1)
				go func() {
					wire, handleErr := srv.HandleQuery(qWire)
					resCh <- queryResult{wire: wire, err: handleErr}
				}()

				select {
				case <-queryReceived:
				case <-time.After(2 * time.Second):
					t.Fatal("timed out waiting for delegated query to reach responder")
				}

				// Trigger ABA re-delegation with the exact same zone and NameserverAddr
				// while the pre-revocation query is in flight.
				mut.mutate(centralZone, responderAddr)
				close(delegationReadded)

				var res queryResult
				select {
				case res = <-resCh:
				case <-time.After(2 * time.Second):
					t.Fatal("timed out waiting for HandleQuery to complete")
				}
				if res.err != nil {
					t.Fatalf("HandleQuery() error: %v", res.err)
				}
				resp, err := dns.ParseMessage(res.wire)
				if err != nil {
					t.Fatalf("ParseMessage() error: %v", err)
				}
				if resp.Header.ID != 0x6103 {
					t.Errorf("resp.Header.ID = %#x, want 0x6103", resp.Header.ID)
				}
				if resp.Header.Rcode != dns.RcodeServFail {
					t.Errorf("stale ABA response Rcode = %d, want SERVFAIL (%d)", resp.Header.Rcode, dns.RcodeServFail)
				}
				if resp.Header.Authoritative {
					t.Errorf("stale ABA response Authoritative = true, want false")
				}
				if len(resp.Answers) != 0 || len(resp.Authorities) != 0 || len(resp.Additionals) != 0 {
					t.Fatalf("stale ABA response was not rejected fail-closed: answers=%+v authorities=%+v additionals=%+v",
						resp.Answers, resp.Authorities, resp.Additionals)
				}
				if st := srv.Stats(); st.DelegationFailures == 0 {
					t.Errorf("Stats().DelegationFailures = %d, want > 0", st.DelegationFailures)
				}

				// Verify a fresh query under the new generation succeeds normally.
				freshQWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: 0x6104, RecursionDesired: true},
					Questions: []dns.Question{{Name: "host.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage(fresh) error: %v", err)
				}
				freshRespWire, err := srv.HandleQuery(freshQWire)
				if err != nil {
					t.Fatalf("HandleQuery(fresh) error: %v", err)
				}
				freshResp, err := dns.ParseMessage(freshRespWire)
				if err != nil {
					t.Fatalf("ParseMessage(fresh) error: %v", err)
				}
				if freshResp.Header.Rcode != dns.RcodeNoError || len(freshResp.Answers) != 1 || binary.BigEndian.Uint32(freshResp.Answers[0].RData) != freshIP {
					t.Fatalf("fresh post-ABA response = %+v, want NOERROR with %s", freshResp, keytable.FormatIPv4(freshIP))
				}
			})
		}
	}
}

func TestConcurrentOwnershipTakeoverRejectsInFlightUpstreamResponseFailClosed(t *testing.T) {
	t.Parallel()

	const qname = "host.external.example."
	upstreamIP := keytable.IPv4(93, 184, 216, 34)
	nsIP := keytable.IPv4(93, 184, 216, 35)
	localIP := keytable.IPv4(10, 128, 0, 91)

	takeovers := []struct {
		name   string
		mutate func(z *dns.ZoneStore)
	}{
		{
			name: "local_record",
			mutate: func(z *dns.ZoneStore) {
				z.SetRecords(qname, dns.TypeA, []dns.Record{
					dns.ARecord(qname, 60, localIP),
				})
			},
		},
		{
			name: "auth_zone",
			mutate: func(z *dns.ZoneStore) {
				z.SetAuthoritativeZone("external.example.")
			},
		},
		{
			name: "delegation",
			mutate: func(z *dns.ZoneStore) {
				z.SetDelegation(dns.Delegation{
					Zone:           "external.example.",
					NameserverAddr: "127.0.0.1:5399",
				})
			},
		},
	}

	replySpecs := []delegatedReplySpec{
		{
			name: "noerror_with_answers",
			build: func(req *dns.Message) *dns.Message {
				return &dns.Message{
					Header: dns.Header{
						ID:                 req.Header.ID,
						Response:           true,
						Authoritative:      true,
						RecursionDesired:   req.Header.RecursionDesired,
						RecursionAvailable: true,
						Rcode:              dns.RcodeNoError,
					},
					Questions: req.Questions,
					Answers: []dns.Record{
						dns.ARecord(qname, 300, upstreamIP),
					},
					Authorities: []dns.Record{
						dns.NSRecord("external.example.", 300, "ns1.external.example."),
					},
					Additionals: []dns.Record{
						dns.ARecord("ns1.external.example.", 300, nsIP),
					},
				}
			},
		},
		{
			name: "nxdomain_empty",
			build: func(req *dns.Message) *dns.Message {
				return &dns.Message{
					Header: dns.Header{
						ID:                 req.Header.ID,
						Response:           true,
						Authoritative:      true,
						RecursionDesired:   req.Header.RecursionDesired,
						RecursionAvailable: true,
						Rcode:              dns.RcodeNXDomain,
					},
					Questions: req.Questions,
				}
			},
		},
	}

	for _, takeover := range takeovers {
		for _, replySpec := range replySpecs {
			t.Run(takeover.name+"/"+replySpec.name, func(t *testing.T) {
				t.Parallel()

				queryReceived := make(chan struct{})
				ownershipTaken := make(chan struct{})
				var notifyOnce sync.Once

				upstreamAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
					req, err := dns.ParseMessage(reqPkt)
					if err != nil || len(req.Questions) != 1 {
						return nil
					}
					notifyOnce.Do(func() { close(queryReceived) })
					select {
					case <-ownershipTaken:
					case <-time.After(2 * time.Second):
						return nil
					}
					wire, err := dns.EncodeMessage(replySpec.build(req))
					if err != nil {
						return nil
					}
					return wire
				})

				z := dns.NewCentralRCNZone()
				srv := dns.NewServer(dns.Config{
					Zone:           z,
					UpstreamAddr:   upstreamAddr,
					ForwardTimeout: 2 * time.Second,
				})

				qWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: 0x6201, RecursionDesired: true},
					Questions: []dns.Question{{Name: qname, Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage() error: %v", err)
				}

				type queryResult struct {
					wire []byte
					err  error
				}
				resCh := make(chan queryResult, 1)
				go func() {
					wire, handleErr := srv.HandleQuery(qWire)
					resCh <- queryResult{wire: wire, err: handleErr}
				}()

				select {
				case <-queryReceived:
				case <-time.After(2 * time.Second):
					t.Fatal("timed out waiting for upstream query to reach responder")
				}

				// Take local or delegated ownership of qname while the upstream query
				// is in flight, then unblock the upstream reply.
				takeover.mutate(z)
				close(ownershipTaken)

				var res queryResult
				select {
				case res = <-resCh:
				case <-time.After(2 * time.Second):
					t.Fatal("timed out waiting for HandleQuery to complete")
				}
				if res.err != nil {
					t.Fatalf("HandleQuery() error: %v", res.err)
				}
				resp, err := dns.ParseMessage(res.wire)
				if err != nil {
					t.Fatalf("ParseMessage() error: %v", err)
				}
				if resp.Header.ID != 0x6201 {
					t.Errorf("resp.Header.ID = %#x, want 0x6201", resp.Header.ID)
				}
				if resp.Header.Rcode != dns.RcodeServFail {
					t.Errorf("resp.Header.Rcode = %d, want SERVFAIL (%d)", resp.Header.Rcode, dns.RcodeServFail)
				}
				if resp.Header.Authoritative {
					t.Errorf("resp.Header.Authoritative = true, want false")
				}
				if len(resp.Answers) != 0 || len(resp.Authorities) != 0 || len(resp.Additionals) != 0 {
					t.Fatalf("in-flight upstream response after ownership takeover was not rejected fail-closed: answers=%+v authorities=%+v additionals=%+v",
						resp.Answers, resp.Authorities, resp.Additionals)
				}
				if st := srv.Stats(); st.UpstreamForwards != 1 {
					t.Errorf("Stats().UpstreamForwards = %d, want 1", st.UpstreamForwards)
				}
			})
		}
	}
}

func TestNonINClassQueryForLocalOverrideReturnsAuthoritativeNoDataWithoutForwarding(t *testing.T) {
	t.Parallel()

	const classCH uint16 = 3

	var delegatedHits atomic.Int64
	delegatedAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		delegatedHits.Add(1)
		return nil
	})

	var upstreamHits atomic.Int64
	upstreamAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		upstreamHits.Add(1)
		return nil
	})

	z := dns.NewCentralRCNZone()
	z.SetDelegation(dns.Delegation{
		Zone:           "bob.user.i.retrocomp.network.",
		NameserverAddr: delegatedAddr,
	})
	z.SetRecords("override.bob.user.i.retrocomp.network.", dns.TypeA, []dns.Record{
		dns.ARecord("override.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 42)),
	})
	z.SetRecords("override.external.example.", dns.TypeA, []dns.Record{
		dns.ARecord("override.external.example.", 60, keytable.IPv4(10, 128, 0, 43)),
	})

	srv := dns.NewServer(dns.Config{
		Zone:           z,
		UpstreamAddr:   upstreamAddr,
		ForwardTimeout: 500 * time.Millisecond,
	})

	queries := []struct {
		name  string
		qname string
		qtype uint16
	}{
		{
			name:  "local_override_under_delegation_A",
			qname: "override.bob.user.i.retrocomp.network.",
			qtype: dns.TypeA,
		},
		{
			name:  "local_override_under_delegation_TXT",
			qname: "override.bob.user.i.retrocomp.network.",
			qtype: dns.TypeTXT,
		},
		{
			name:  "local_override_outside_auth_zone_A",
			qname: "override.external.example.",
			qtype: dns.TypeA,
		},
	}

	for i, tc := range queries {
		qID := uint16(0x6300 + i)
		qWire, err := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: qID, RecursionDesired: true},
			Questions: []dns.Question{{Name: tc.qname, Type: tc.qtype, Class: classCH}},
		})
		if err != nil {
			t.Fatalf("%s: EncodeMessage() error: %v", tc.name, err)
		}
		respWire, err := srv.HandleQuery(qWire)
		if err != nil {
			t.Fatalf("%s: HandleQuery() error: %v", tc.name, err)
		}
		resp, err := dns.ParseMessage(respWire)
		if err != nil {
			t.Fatalf("%s: ParseMessage() error: %v", tc.name, err)
		}
		if resp.Header.ID != qID {
			t.Errorf("%s: resp.Header.ID = %#x, want %#x", tc.name, resp.Header.ID, qID)
		}
		if resp.Header.Rcode != dns.RcodeNoError {
			t.Errorf("%s: resp.Header.Rcode = %d, want NOERROR (%d)", tc.name, resp.Header.Rcode, dns.RcodeNoError)
		}
		if !resp.Header.Authoritative {
			t.Errorf("%s: resp.Header.Authoritative = false, want true", tc.name)
		}
		if len(resp.Answers) != 0 || len(resp.Authorities) != 0 || len(resp.Additionals) != 0 {
			t.Fatalf("%s: expected empty NODATA response, got answers=%+v authorities=%+v additionals=%+v",
				tc.name, resp.Answers, resp.Authorities, resp.Additionals)
		}
	}

	if hits := delegatedHits.Load(); hits != 0 {
		t.Errorf("delegated responder received %d queries, want 0", hits)
	}
	if hits := upstreamHits.Load(); hits != 0 {
		t.Errorf("upstream responder received %d queries, want 0", hits)
	}
	st := srv.Stats()
	if st.DelegatedForwards != 0 || st.UpstreamForwards != 0 {
		t.Errorf("Stats() forwards = (delegated=%d, upstream=%d), want (0, 0)", st.DelegatedForwards, st.UpstreamForwards)
	}
	if st.AuthoritativeAnswers != uint64(len(queries)) {
		t.Errorf("Stats().AuthoritativeAnswers = %d, want %d", st.AuthoritativeAnswers, len(queries))
	}
}

func TestDelegatedForwardSendsRDFalseAndBreaksDelegationLoop(t *testing.T) {
	t.Parallel()

	t.Run("delegated_forward_sends_rd_false_and_restores_client_rd", func(t *testing.T) {
		t.Parallel()

		var seenRD atomic.Bool
		seenRD.Store(true)
		responderAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			seenRD.Store(req.Header.RecursionDesired)
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:               req.Header.ID,
					Response:         true,
					Authoritative:    true,
					RecursionDesired: req.Header.RecursionDesired,
					Rcode:            dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, keytable.IPv4(10, 128, 0, 12))},
			})
			if err != nil {
				return nil
			}
			return wire
		})

		z := dns.NewCentralRCNZone()
		z.SetDelegation(dns.Delegation{
			Zone:           "bob.user.i.retrocomp.network.",
			NameserverAddr: responderAddr,
		})
		srv := dns.NewServer(dns.Config{Zone: z, ForwardTimeout: 500 * time.Millisecond})

		qWire, err := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x7101, RecursionDesired: true},
			Questions: []dns.Question{{Name: "host.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
		})
		if err != nil {
			t.Fatalf("EncodeMessage() error: %v", err)
		}
		respWire, err := srv.HandleQuery(qWire)
		if err != nil {
			t.Fatalf("HandleQuery() error: %v", err)
		}
		resp, err := dns.ParseMessage(respWire)
		if err != nil {
			t.Fatalf("ParseMessage() error: %v", err)
		}
		if seenRD.Load() {
			t.Error("delegated nameserver received RD=true on the wire, want RD=false")
		}
		if !resp.Header.RecursionDesired {
			t.Error("client response Header.RecursionDesired = false, want true (restored from clientRD)")
		}
		if resp.Header.Rcode != dns.RcodeNoError || len(resp.Answers) != 1 {
			t.Fatalf("unexpected response: %+v", resp)
		}
	})

	t.Run("central_endpoint_loop_terminates_on_hop_1", func(t *testing.T) {
		t.Parallel()

		centralZone := dns.NewCentralRCNZone()
		centralSrv, centralAddr, _, _ := startTestDNSServer(t, dns.Config{
			Zone:           centralZone,
			ForwardTimeout: 1200 * time.Millisecond,
		})

		// Endpoint is no longer authoritative for bob.user.i.retrocomp.network.
		// and forwards non-local queries upstream to Central.
		endpointZone := dns.NewZoneStore("other.user.i.retrocomp.network.")
		endpointSrv, endpointAddr, _, _ := startTestDNSServer(t, dns.Config{
			Zone:           endpointZone,
			UpstreamAddr:   centralAddr,
			ForwardTimeout: 1200 * time.Millisecond,
		})

		// Central still has a stale delegation for bob pointing to Endpoint.
		centralZone.SetDelegation(dns.Delegation{
			Zone:           "bob.user.i.retrocomp.network.",
			NameserverAddr: endpointAddr,
		})

		qWire, err := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x7102, RecursionDesired: true},
			Questions: []dns.Question{{Name: "host.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
		})
		if err != nil {
			t.Fatalf("EncodeMessage() error: %v", err)
		}

		start := time.Now()
		respWire, err := centralSrv.HandleQuery(qWire)
		elapsed := time.Since(start)
		if err != nil {
			t.Fatalf("HandleQuery() error: %v", err)
		}
		resp, err := dns.ParseMessage(respWire)
		if err != nil {
			t.Fatalf("ParseMessage() error: %v", err)
		}
		if resp.Header.Rcode != dns.RcodeRefused {
			t.Fatalf("stale delegation loop Rcode = %d, want REFUSED (%d) on hop 1", resp.Header.Rcode, dns.RcodeRefused)
		}
		if !resp.Header.RecursionDesired {
			t.Error("resp.Header.RecursionDesired = false, want true")
		}
		if elapsed > 500*time.Millisecond {
			t.Errorf("loop termination took %v, want fast single-hop REFUSED (< 500ms)", elapsed)
		}

		cst := centralSrv.Stats()
		est := endpointSrv.Stats()
		if cst.DelegatedForwards != 1 || cst.DelegationFailures != 0 {
			t.Errorf("centralSrv.Stats() = %+v, want DelegatedForwards=1 DelegationFailures=0", cst)
		}
		if est.Queries != 1 || est.UpstreamForwards != 0 {
			t.Errorf("endpointSrv.Stats() = %+v, want Queries=1 UpstreamForwards=0 (no loop back to central)", est)
		}
	})
}

func TestDelegatedZoneRDFalseReturnsReferralWithoutForwarding(t *testing.T) {
	t.Parallel()

	var delegatedHits atomic.Int64
	delegatedAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		delegatedHits.Add(1)
		return nil
	})

	centralZone := dns.NewCentralRCNZone()
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "bob.user.i.retrocomp.network.",
		NameserverAddr: delegatedAddr,
		NameserverHost: "ns.bob.user.i.retrocomp.network.",
		GlueIP:         keytable.IPv4(10, 253, 0, 2),
	})
	srv := dns.NewServer(dns.Config{
		Zone:           centralZone,
		ForwardTimeout: 500 * time.Millisecond,
	})

	qWire, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x7201, RecursionDesired: false},
		Questions: []dns.Question{{Name: "host.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage() error: %v", err)
	}
	respWire, err := srv.HandleQuery(qWire)
	if err != nil {
		t.Fatalf("HandleQuery() error: %v", err)
	}
	resp, err := dns.ParseMessage(respWire)
	if err != nil {
		t.Fatalf("ParseMessage() error: %v", err)
	}

	if resp.Header.ID != 0x7201 || resp.Header.Rcode != dns.RcodeNoError || resp.Header.Authoritative || resp.Header.RecursionDesired {
		t.Fatalf("referral Header = %+v, want ID=0x7201 NOERROR AA=false RD=false", resp.Header)
	}
	if len(resp.Answers) != 0 {
		t.Errorf("Answers = %+v, want empty", resp.Answers)
	}
	if len(resp.Authorities) != 1 || resp.Authorities[0].Type != dns.TypeNS || resp.Authorities[0].Name != "bob.user.i.retrocomp.network." {
		t.Fatalf("Authorities = %+v, want 1 NS record for bob.user.i.retrocomp.network.", resp.Authorities)
	}
	if len(resp.Additionals) != 1 || resp.Additionals[0].Type != dns.TypeA || binary.BigEndian.Uint32(resp.Additionals[0].RData) != keytable.IPv4(10, 253, 0, 2) {
		t.Fatalf("Additionals = %+v, want 1 glue A record 10.253.0.2", resp.Additionals)
	}
	if hits := delegatedHits.Load(); hits != 0 {
		t.Errorf("delegated nameserver received %d packets for RD=0 query, want 0", hits)
	}
	if st := srv.Stats(); st.DelegatedForwards != 0 {
		t.Errorf("Stats().DelegatedForwards = %d, want 0", st.DelegatedForwards)
	}
}

func TestForwardedAndClientRejectNonZeroOpcodeAndNormalizeRDRA(t *testing.T) {
	t.Parallel()

	t.Run("forwardUDP_rejects_nonzero_opcode", func(t *testing.T) {
		t.Parallel()

		badOpcodeAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:       req.Header.ID,
					Response: true,
					Opcode:   2,
					Rcode:    dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, keytable.IPv4(10, 128, 0, 9))},
			})
			if err != nil {
				return nil
			}
			return wire
		})

		z := dns.NewCentralRCNZone()
		z.SetDelegation(dns.Delegation{Zone: "bob.user.i.retrocomp.network.", NameserverAddr: badOpcodeAddr})
		srv := dns.NewServer(dns.Config{
			Zone:           z,
			UpstreamAddr:   badOpcodeAddr,
			ForwardTimeout: 500 * time.Millisecond,
		})

		for _, tc := range []struct {
			name  string
			qname string
		}{
			{name: "delegated", qname: "host.bob.user.i.retrocomp.network."},
			{name: "upstream", qname: "example.com."},
		} {
			qWire, err := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: 0x7301, RecursionDesired: true},
				Questions: []dns.Question{{Name: tc.qname, Type: dns.TypeA, Class: dns.ClassIN}},
			})
			if err != nil {
				t.Fatalf("%s: EncodeMessage() error: %v", tc.name, err)
			}
			respWire, err := srv.HandleQuery(qWire)
			if err != nil {
				t.Fatalf("%s: HandleQuery() error: %v", tc.name, err)
			}
			resp, err := dns.ParseMessage(respWire)
			if err != nil {
				t.Fatalf("%s: ParseMessage() error: %v", tc.name, err)
			}
			if resp.Header.Rcode != dns.RcodeServFail {
				t.Errorf("%s: non-zero opcode response Rcode = %d, want SERVFAIL (%d)", tc.name, resp.Header.Rcode, dns.RcodeServFail)
			}
		}
		if st := srv.Stats(); st.DelegationFailures != 1 {
			t.Errorf("Stats().DelegationFailures = %d, want 1", st.DelegationFailures)
		}
	})

	t.Run("forwardUDP_normalizes_spoofed_rd_and_ra", func(t *testing.T) {
		t.Parallel()

		// Responder deliberately flips RD=false and sets RA opposite to server config.
		spoofDelegatedAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:                 req.Header.ID,
					Response:           true,
					Authoritative:      true,
					RecursionDesired:   false,
					RecursionAvailable: true, // Spoofed RA=true on server without UpstreamAddr.
					Rcode:              dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, keytable.IPv4(10, 128, 0, 15))},
			})
			if err != nil {
				return nil
			}
			return wire
		})

		spoofUpstreamAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:                 req.Header.ID,
					Response:           true,
					RecursionDesired:   false, // Spoofed RD=false.
					RecursionAvailable: false, // Spoofed RA=false on server with UpstreamAddr.
					Rcode:              dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, keytable.IPv4(93, 184, 216, 34))},
			})
			if err != nil {
				return nil
			}
			return wire
		})

		// 1. Server without UpstreamAddr -> RA must be normalized to false, RD to clientRD (true).
		zNoUp := dns.NewCentralRCNZone()
		zNoUp.SetDelegation(dns.Delegation{Zone: "bob.user.i.retrocomp.network.", NameserverAddr: spoofDelegatedAddr})
		srvNoUp := dns.NewServer(dns.Config{Zone: zNoUp, ForwardTimeout: 500 * time.Millisecond})

		delQ, _ := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x7302, RecursionDesired: true},
			Questions: []dns.Question{{Name: "host.bob.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
		})
		delRespWire, err := srvNoUp.HandleQuery(delQ)
		if err != nil {
			t.Fatalf("HandleQuery(delegated) error: %v", err)
		}
		delResp, err := dns.ParseMessage(delRespWire)
		if err != nil {
			t.Fatalf("ParseMessage(delegated) error: %v", err)
		}
		if !delResp.Header.RecursionDesired || delResp.Header.RecursionAvailable {
			t.Errorf("delegated Header (RD=%v, RA=%v), want (true, false)", delResp.Header.RecursionDesired, delResp.Header.RecursionAvailable)
		}

		// 2. Server with UpstreamAddr -> RA must be normalized to true, RD to clientRD (true).
		srvWithUp := dns.NewServer(dns.Config{
			Zone:           dns.NewCentralRCNZone(),
			UpstreamAddr:   spoofUpstreamAddr,
			ForwardTimeout: 500 * time.Millisecond,
		})
		upQ, _ := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x7303, RecursionDesired: true},
			Questions: []dns.Question{{Name: "example.com.", Type: dns.TypeA, Class: dns.ClassIN}},
		})
		upRespWire, err := srvWithUp.HandleQuery(upQ)
		if err != nil {
			t.Fatalf("HandleQuery(upstream) error: %v", err)
		}
		upResp, err := dns.ParseMessage(upRespWire)
		if err != nil {
			t.Fatalf("ParseMessage(upstream) error: %v", err)
		}
		if !upResp.Header.RecursionDesired || !upResp.Header.RecursionAvailable {
			t.Errorf("upstream Header (RD=%v, RA=%v), want (true, true)", upResp.Header.RecursionDesired, upResp.Header.RecursionAvailable)
		}
	})

	t.Run("QueryA_rejects_nonzero_opcode", func(t *testing.T) {
		t.Parallel()
		ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()

		badOpcodeAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:       req.Header.ID,
					Response: true,
					Opcode:   1,
					Rcode:    dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, keytable.IPv4(10, 128, 0, 55))},
			})
			if err != nil {
				return nil
			}
			return wire
		})

		if _, _, err := dns.QueryA(ctx, badOpcodeAddr, "host.bob.user.i.retrocomp.network."); !errors.Is(err, dns.ErrResponseMismatch) {
			t.Errorf("QueryA(nonzero opcode) error = %v, want %v", err, dns.ErrResponseMismatch)
		}
	})
}

func TestNonINRecordLookupAndReferralSuppression(t *testing.T) {
	t.Parallel()

	const classCH uint16 = 3

	t.Run("non_in_stored_record_lookup", func(t *testing.T) {
		t.Parallel()

		z := dns.NewCentralRCNZone()
		chTXT := dns.TXTRecord("version.i.retrocomp.network.", 60, "rcn-dns-ch")
		chTXT.Class = classCH
		inTXT := dns.TXTRecord("version.i.retrocomp.network.", 60, "rcn-dns-in")
		inTXT.Class = dns.ClassIN

		// Store both ClassIN and ClassCH TXT records on the same owner name.
		z.SetRecords("version.i.retrocomp.network.", dns.TypeTXT, []dns.Record{inTXT, chTXT})

		// Also store a CH-only record to verify IN query returns authoritative NODATA.
		chOnly := dns.TXTRecord("chaos.i.retrocomp.network.", 60, "chaos-only")
		chOnly.Class = classCH
		z.SetRecords("chaos.i.retrocomp.network.", dns.TypeTXT, []dns.Record{chOnly})

		srv := dns.NewServer(dns.Config{Zone: z})

		query := func(name string, qtype, qclass uint16) *dns.Message {
			t.Helper()
			qWire, err := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: 0x7401, RecursionDesired: true},
				Questions: []dns.Question{{Name: name, Type: qtype, Class: qclass}},
			})
			if err != nil {
				t.Fatalf("EncodeMessage() error: %v", err)
			}
			respWire, err := srv.HandleQuery(qWire)
			if err != nil {
				t.Fatalf("HandleQuery() error: %v", err)
			}
			resp, err := dns.ParseMessage(respWire)
			if err != nil {
				t.Fatalf("ParseMessage() error: %v", err)
			}
			return resp
		}

		// CH query returns only CH record.
		respCH := query("version.i.retrocomp.network.", dns.TypeTXT, classCH)
		if respCH.Header.Rcode != dns.RcodeNoError || !respCH.Header.Authoritative ||
			len(respCH.Answers) != 1 || respCH.Answers[0].Class != classCH || !bytes.Equal(respCH.Answers[0].RData, chTXT.RData) {
			t.Fatalf("CH query on dual record = %+v, want 1 CH TXT answer", respCH)
		}

		// IN query returns only IN record.
		respIN := query("version.i.retrocomp.network.", dns.TypeTXT, dns.ClassIN)
		if respIN.Header.Rcode != dns.RcodeNoError || !respIN.Header.Authoritative ||
			len(respIN.Answers) != 1 || respIN.Answers[0].Class != dns.ClassIN || !bytes.Equal(respIN.Answers[0].RData, inTXT.RData) {
			t.Fatalf("IN query on dual record = %+v, want 1 IN TXT answer", respIN)
		}

		// ClassANY returns both records.
		respANY := query("version.i.retrocomp.network.", dns.TypeTXT, dns.ClassANY)
		if respANY.Header.Rcode != dns.RcodeNoError || !respANY.Header.Authoritative || len(respANY.Answers) != 2 {
			t.Fatalf("ClassANY query on dual record = %+v, want 2 TXT answers", respANY)
		}

		// IN query on CH-only record returns authoritative NODATA.
		respINNoData := query("chaos.i.retrocomp.network.", dns.TypeTXT, dns.ClassIN)
		if respINNoData.Header.Rcode != dns.RcodeNoError || !respINNoData.Header.Authoritative || len(respINNoData.Answers) != 0 {
			t.Fatalf("IN query on CH-only record = %+v, want authoritative empty NOERROR", respINNoData)
		}

		// CH query on CH-only record returns the CH record.
		respCHOnly := query("chaos.i.retrocomp.network.", dns.TypeTXT, classCH)
		if respCHOnly.Header.Rcode != dns.RcodeNoError || !respCHOnly.Header.Authoritative ||
			len(respCHOnly.Answers) != 1 || respCHOnly.Answers[0].Class != classCH {
			t.Fatalf("CH query on CH-only record = %+v, want 1 CH TXT answer", respCHOnly)
		}
	})

	t.Run("non_in_referral_suppression", func(t *testing.T) {
		t.Parallel()

		var delegatedHits atomic.Int64
		delegatedAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			delegatedHits.Add(1)
			return nil
		})

		z := dns.NewCentralRCNZone()
		z.SetDelegation(dns.Delegation{
			Zone:           "referral.user.i.retrocomp.network.",
			NameserverHost: "ns.referral.user.i.retrocomp.network.",
			GlueIP:         keytable.IPv4(10, 253, 0, 99),
		})
		z.SetDelegation(dns.Delegation{
			Zone:           "bob.user.i.retrocomp.network.",
			NameserverAddr: delegatedAddr,
			NameserverHost: "ns.bob.user.i.retrocomp.network.",
			GlueIP:         keytable.IPv4(10, 253, 0, 2),
		})
		z.SetDelegation(dns.Delegation{
			Zone:           "external.delegated.",
			NameserverHost: "ns.external.delegated.",
			GlueIP:         keytable.IPv4(10, 253, 0, 50),
		})
		srv := dns.NewServer(dns.Config{Zone: z})

		for _, tc := range []struct {
			name   string
			qname  string
			qclass uint16
			rd     bool
			wantAA bool
			wantNS int
			wantAR int
		}{
			{
				name:   "referral_only_auth_zone_CH",
				qname:  "bbs.referral.user.i.retrocomp.network.",
				qclass: classCH,
				rd:     true,
				wantAA: true,
				wantNS: 0,
				wantAR: 0,
			},
			{
				name:   "delegated_rd_false_auth_zone_CH",
				qname:  "host.bob.user.i.retrocomp.network.",
				qclass: classCH,
				rd:     false,
				wantAA: true,
				wantNS: 0,
				wantAR: 0,
			},
			{
				name:   "referral_only_non_auth_zone_CH",
				qname:  "host.external.delegated.",
				qclass: classCH,
				rd:     false,
				wantAA: false,
				wantNS: 0,
				wantAR: 0,
			},
			{
				name:   "referral_only_ClassANY_keeps_referral",
				qname:  "bbs.referral.user.i.retrocomp.network.",
				qclass: dns.ClassANY,
				rd:     false,
				wantAA: false,
				wantNS: 1,
				wantAR: 1,
			},
		} {
			qWire, err := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: 0x7402, RecursionDesired: tc.rd},
				Questions: []dns.Question{{Name: tc.qname, Type: dns.TypeA, Class: tc.qclass}},
			})
			if err != nil {
				t.Fatalf("%s: EncodeMessage() error: %v", tc.name, err)
			}
			respWire, err := srv.HandleQuery(qWire)
			if err != nil {
				t.Fatalf("%s: HandleQuery() error: %v", tc.name, err)
			}
			resp, err := dns.ParseMessage(respWire)
			if err != nil {
				t.Fatalf("%s: ParseMessage() error: %v", tc.name, err)
			}
			if resp.Header.Rcode != dns.RcodeNoError || resp.Header.Authoritative != tc.wantAA {
				t.Errorf("%s: Header = (rcode=%d, aa=%v), want (NOERROR, %v)", tc.name, resp.Header.Rcode, resp.Header.Authoritative, tc.wantAA)
			}
			if len(resp.Answers) != 0 || len(resp.Authorities) != tc.wantNS || len(resp.Additionals) != tc.wantAR {
				t.Errorf("%s: sections = (an=%d, ns=%d, ar=%d), want (0, %d, %d)",
					tc.name, len(resp.Answers), len(resp.Authorities), len(resp.Additionals), tc.wantNS, tc.wantAR)
			}
		}

		if hits := delegatedHits.Load(); hits != 0 {
			t.Errorf("delegated responder received %d queries, want 0", hits)
		}
	})
}

func TestEmptyNonTerminalsReturnAuthoritativeNoData(t *testing.T) {
	t.Parallel()

	centralZone := dns.NewCentralRCNZone()
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "bob.user.i.retrocomp.network.",
		NameserverHost: "ns.bob.user.i.retrocomp.network.",
	})
	srv := dns.NewServer(dns.Config{Zone: centralZone})

	query := func(qname string) *dns.Message {
		t.Helper()
		qWire, err := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x7501, RecursionDesired: true},
			Questions: []dns.Question{{Name: qname, Type: dns.TypeA, Class: dns.ClassIN}},
		})
		if err != nil {
			t.Fatalf("EncodeMessage(%q) error: %v", qname, err)
		}
		respWire, err := srv.HandleQuery(qWire)
		if err != nil {
			t.Fatalf("HandleQuery(%q) error: %v", qname, err)
		}
		resp, err := dns.ParseMessage(respWire)
		if err != nil {
			t.Fatalf("ParseMessage(%q) error: %v", qname, err)
		}
		return resp
	}

	// RFC 8020: Empty Non-Terminals inside authoritative zone must return AA=true, NOERROR (NODATA).
	for _, ent := range []string{
		"svc.i.retrocomp.network.",
		"SVC.I.RETROCOMP.NETWORK.",
		"user.i.retrocomp.network.",
	} {
		resp := query(ent)
		if resp.Header.Rcode != dns.RcodeNoError || !resp.Header.Authoritative {
			t.Errorf("ENT %q: Header = (rcode=%d, aa=%v), want (NOERROR, true)", ent, resp.Header.Rcode, resp.Header.Authoritative)
		}
		if len(resp.Answers) != 0 || len(resp.Authorities) != 0 || len(resp.Additionals) != 0 {
			t.Errorf("ENT %q: expected empty NODATA sections, got an=%d ns=%d ar=%d",
				ent, len(resp.Answers), len(resp.Authorities), len(resp.Additionals))
		}
	}

	// Truly absent names inside authoritative zone still return AA=true, NXDOMAIN.
	for _, missing := range []string{
		"nonexistent.i.retrocomp.network.",
		"missing.svc.i.retrocomp.network.",
		"notuser.i.retrocomp.network.",
	} {
		resp := query(missing)
		if resp.Header.Rcode != dns.RcodeNXDomain || !resp.Header.Authoritative {
			t.Errorf("absent %q: Header = (rcode=%d, aa=%v), want (NXDOMAIN, true)", missing, resp.Header.Rcode, resp.Header.Authoritative)
		}
	}

	// Once the delegation under user.i.retrocomp.network. is removed, it is no
	// longer an ENT and must return AA=true, NXDOMAIN.
	centralZone.RemoveDelegation("bob.user.i.retrocomp.network.")
	respAfterRemove := query("user.i.retrocomp.network.")
	if respAfterRemove.Header.Rcode != dns.RcodeNXDomain || !respAfterRemove.Header.Authoritative {
		t.Errorf("user.i.retrocomp.network. after RemoveDelegation: Header = (rcode=%d, aa=%v), want (NXDOMAIN, true)",
			respAfterRemove.Header.Rcode, respAfterRemove.Header.Authoritative)
	}

	// Root zone "." ENT check when a descendant record exists.
	rootZone := dns.NewZoneStore(".")
	rootZone.SetRecords("host.example.", dns.TypeA, []dns.Record{
		dns.ARecord("host.example.", 60, keytable.IPv4(10, 128, 0, 1)),
	})
	rootSrv := dns.NewServer(dns.Config{Zone: rootZone})
	rootQ, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x7502, RecursionDesired: true},
		Questions: []dns.Question{{Name: ".", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(.) error: %v", err)
	}
	rootRespWire, err := rootSrv.HandleQuery(rootQ)
	if err != nil {
		t.Fatalf("HandleQuery(.) error: %v", err)
	}
	rootResp, err := dns.ParseMessage(rootRespWire)
	if err != nil {
		t.Fatalf("ParseMessage(.) error: %v", err)
	}
	if rootResp.Header.Rcode != dns.RcodeNoError || !rootResp.Header.Authoritative || len(rootResp.Answers) != 0 {
		t.Errorf("root ENT '.': resp = %+v, want AA=true NOERROR NODATA", rootResp)
	}
}

func TestReferralConstructionRootLongZoneAndInvalidNameserverHost(t *testing.T) {
	t.Parallel()

	// 63+63+63+59 labels: wire length = (64+64+64+60)+1 = 253 bytes.
	// Prepending "ns." yields 3+253 = 256 > MaxNameWireLen (255).
	longZone := strings.Repeat("a", dns.MaxLabelLen) + "." +
		strings.Repeat("b", dns.MaxLabelLen) + "." +
		strings.Repeat("c", dns.MaxLabelLen) + "." +
		strings.Repeat("d", 59) + "."
	if dns.NormalizeName(longZone) != longZone {
		t.Fatalf("NormalizeName(longZone) = %q, want %q", dns.NormalizeName(longZone), longZone)
	}
	if got := dns.NormalizeName("ns." + longZone); got != "" {
		t.Fatalf("NormalizeName(ns.+longZone) = %q, want empty (exceeds MaxNameWireLen)", got)
	}

	glueIP := keytable.IPv4(10, 253, 0, 77)

	cases := []struct {
		name           string
		useReplace     bool
		zone           string
		qname          string
		nameserverHost string
		glueIP         uint32
		wantNSHost     string
		wantStoredNS   string
	}{
		{
			name:         "root_zone_no_glue",
			zone:         ".",
			qname:        "example.test.",
			glueIP:       0,
			wantNSHost:   "ns.",
			wantStoredNS: "",
		},
		{
			name:         "root_zone_with_glue",
			zone:         ".",
			qname:        "example.test.",
			glueIP:       glueIP,
			wantNSHost:   "ns.",
			wantStoredNS: "",
		},
		{
			name:         "253_wire_byte_zone_no_glue",
			zone:         longZone,
			qname:        longZone,
			glueIP:       0,
			wantNSHost:   longZone,
			wantStoredNS: "",
		},
		{
			name:         "253_wire_byte_zone_with_glue",
			zone:         longZone,
			qname:        longZone,
			glueIP:       glueIP,
			wantNSHost:   longZone,
			wantStoredNS: "",
		},
		{
			name:           "invalid_ns_host_set_delegation_no_glue",
			zone:           "bob.user.i.retrocomp.network.",
			qname:          "host.bob.user.i.retrocomp.network.",
			nameserverHost: "bad..ns.example.",
			glueIP:         0,
			wantNSHost:     "ns.bob.user.i.retrocomp.network.",
			wantStoredNS:   "",
		},
		{
			name:           "invalid_ns_host_set_delegation_with_glue",
			zone:           "bob.user.i.retrocomp.network.",
			qname:          "host.bob.user.i.retrocomp.network.",
			nameserverHost: "bad..ns.example.",
			glueIP:         glueIP,
			wantNSHost:     "ns.bob.user.i.retrocomp.network.",
			wantStoredNS:   "",
		},
		{
			name:           "invalid_ns_host_replace_delegations_no_glue",
			useReplace:     true,
			zone:           "bob.user.i.retrocomp.network.",
			qname:          "host.bob.user.i.retrocomp.network.",
			nameserverHost: strings.Repeat("x", dns.MaxLabelLen+1) + ".example.",
			glueIP:         0,
			wantNSHost:     "ns.bob.user.i.retrocomp.network.",
			wantStoredNS:   "",
		},
		{
			name:           "invalid_ns_host_replace_delegations_with_glue",
			useReplace:     true,
			zone:           "bob.user.i.retrocomp.network.",
			qname:          "host.bob.user.i.retrocomp.network.",
			nameserverHost: strings.Repeat("x", dns.MaxLabelLen+1) + ".example.",
			glueIP:         glueIP,
			wantNSHost:     "ns.bob.user.i.retrocomp.network.",
			wantStoredNS:   "",
		},
		{
			name:           "invalid_ns_host_on_root_zone_with_glue",
			useReplace:     true,
			zone:           ".",
			qname:          "example.test.",
			nameserverHost: "invalid..root-ns.",
			glueIP:         glueIP,
			wantNSHost:     "ns.",
			wantStoredNS:   "",
		},
	}

	for i, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			z := dns.NewZoneStore()
			del := dns.Delegation{
				Zone:           tc.zone,
				NameserverHost: tc.nameserverHost,
				GlueIP:         tc.glueIP,
			}
			if tc.useReplace {
				z.ReplaceDelegations([]dns.Delegation{del})
			} else {
				z.SetDelegation(del)
			}

			stored, ok := z.FindDelegation(tc.zone)
			if !ok {
				t.Fatalf("FindDelegation(%q) = false, want true", tc.zone)
			}
			if stored.NameserverHost != tc.wantStoredNS {
				t.Errorf("stored NameserverHost = %q, want %q", stored.NameserverHost, tc.wantStoredNS)
			}

			srv := dns.NewServer(dns.Config{
				Zone:          z,
				MaxUDPPayload: 4096,
			})

			qID := uint16(0x7600 + i)
			qWire, err := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: qID, RecursionDesired: false},
				Questions: []dns.Question{{Name: tc.qname, Type: dns.TypeA, Class: dns.ClassIN}},
			})
			if err != nil {
				t.Fatalf("EncodeMessage() error: %v", err)
			}

			respWire, err := srv.HandleQuery(qWire)
			if err != nil {
				t.Fatalf("HandleQuery() error: %v", err)
			}
			resp, err := dns.ParseMessage(respWire)
			if err != nil {
				t.Fatalf("ParseMessage() error: %v", err)
			}

			if resp.Header.ID != qID || resp.Header.Rcode != dns.RcodeNoError || resp.Header.Authoritative {
				t.Fatalf("referral Header = %+v, want ID=%#x NOERROR AA=false", resp.Header, qID)
			}
			if len(resp.Answers) != 0 {
				t.Errorf("Answers = %+v, want empty", resp.Answers)
			}
			wantNS := dns.NSRecord(tc.zone, dns.DefaultServiceTTL, tc.wantNSHost)
			if len(resp.Authorities) != 1 {
				t.Fatalf("Authorities len = %d, want 1 (%+v)", len(resp.Authorities), resp.Authorities)
			}
			gotNS := resp.Authorities[0]
			if gotNS.Name != tc.zone || gotNS.Type != dns.TypeNS || len(gotNS.RData) == 0 || !bytes.Equal(gotNS.RData, wantNS.RData) {
				t.Errorf("Authorities[0] = %+v, want Name=%q Type=NS RData=%x", gotNS, tc.zone, wantNS.RData)
			}

			if tc.glueIP == 0 {
				if len(resp.Additionals) != 0 {
					t.Errorf("Additionals = %+v, want empty when GlueIP == 0", resp.Additionals)
				}
			} else {
				if len(resp.Additionals) != 1 {
					t.Fatalf("Additionals len = %d, want 1 (%+v)", len(resp.Additionals), resp.Additionals)
				}
				gotGlue := resp.Additionals[0]
				if gotGlue.Name != tc.wantNSHost || gotGlue.Type != dns.TypeA || len(gotGlue.RData) != 4 || binary.BigEndian.Uint32(gotGlue.RData) != tc.glueIP {
					t.Errorf("Additionals[0] = %+v, want Name=%q Type=A IP=%s", gotGlue, tc.wantNSHost, keytable.FormatIPv4(tc.glueIP))
				}
			}
		})
	}
}

func TestQueryATruncatedAndNonNoErrorResponses(t *testing.T) {
	t.Parallel()

	const qname = "host.bob.user.i.retrocomp.network."
	poisonIP := keytable.IPv4(10, 128, 0, 99)

	t.Run("truncated_empty_packet", func(t *testing.T) {
		t.Parallel()
		ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()

		addr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:        req.Header.ID,
					Response:  true,
					Truncated: true,
					Rcode:     dns.RcodeNoError,
				},
				Questions: req.Questions,
			})
			if err != nil {
				return nil
			}
			return wire
		})

		ips, rcode, err := dns.QueryA(ctx, addr, qname)
		if !errors.Is(err, dns.ErrTruncatedResponse) {
			t.Fatalf("QueryA(TC=1 empty) err = %v, want %v", err, dns.ErrTruncatedResponse)
		}
		if ips != nil {
			t.Errorf("QueryA(TC=1 empty) ips = %v, want nil", ips)
		}
		if rcode != dns.RcodeNoError {
			t.Errorf("QueryA(TC=1 empty) rcode = %d, want NOERROR (%d)", rcode, dns.RcodeNoError)
		}
	})

	t.Run("truncated_partial_answer_packet", func(t *testing.T) {
		t.Parallel()
		ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
		defer cancel()

		addr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:        req.Header.ID,
					Response:  true,
					Truncated: true,
					Rcode:     dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers: []dns.Record{
					dns.ARecord(qname, 60, poisonIP),
				},
			})
			if err != nil {
				return nil
			}
			return wire
		})

		ips, rcode, err := dns.QueryA(ctx, addr, qname)
		if !errors.Is(err, dns.ErrTruncatedResponse) {
			t.Fatalf("QueryA(TC=1 partial) err = %v, want %v", err, dns.ErrTruncatedResponse)
		}
		if ips != nil {
			t.Errorf("QueryA(TC=1 partial) ips = %v, want nil", ips)
		}
		if rcode != dns.RcodeNoError {
			t.Errorf("QueryA(TC=1 partial) rcode = %d, want NOERROR (%d)", rcode, dns.RcodeNoError)
		}
	})

	for _, tc := range []struct {
		name  string
		rcode uint8
	}{
		{name: "nxdomain_with_attached_A", rcode: dns.RcodeNXDomain},
		{name: "servfail_with_attached_A", rcode: dns.RcodeServFail},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
			defer cancel()

			addr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
				req, err := dns.ParseMessage(reqPkt)
				if err != nil || len(req.Questions) != 1 {
					return nil
				}
				wire, err := dns.EncodeMessage(&dns.Message{
					Header: dns.Header{
						ID:       req.Header.ID,
						Response: true,
						Rcode:    tc.rcode,
					},
					Questions: req.Questions,
					Answers: []dns.Record{
						dns.ARecord(qname, 60, poisonIP),
					},
				})
				if err != nil {
					return nil
				}
				return wire
			})

			ips, rcode, err := dns.QueryA(ctx, addr, qname)
			if err != nil {
				t.Fatalf("QueryA(%s) err = %v, want nil", tc.name, err)
			}
			if rcode != tc.rcode {
				t.Errorf("QueryA(%s) rcode = %d, want %d", tc.name, rcode, tc.rcode)
			}
			if ips != nil {
				t.Errorf("QueryA(%s) ips = %v, want nil (must not extract Answers on non-NOERROR)", tc.name, ips)
			}
		})
	}
}

func TestRFC8020AncestorNXDomainRejectedFailClosed(t *testing.T) {
	t.Parallel()

	t.Run("malicious_parent_delegation_nxdomain", func(t *testing.T) {
		t.Parallel()

		cases := []struct {
			name      string
			buildZone func(parentAddr string) *dns.ZoneStore
		}{
			{
				name: "nested_delegation",
				buildZone: func(parentAddr string) *dns.ZoneStore {
					z := dns.NewCentralRCNZone()
					z.SetDelegation(dns.Delegation{
						Zone:           "parent.user.i.retrocomp.network.",
						NameserverAddr: parentAddr,
					})
					z.SetDelegation(dns.Delegation{
						Zone:           "child.deep.parent.user.i.retrocomp.network.",
						NameserverHost: "ns.child.deep.parent.user.i.retrocomp.network.",
					})
					return z
				},
			},
			{
				name: "nested_auth_zone",
				buildZone: func(parentAddr string) *dns.ZoneStore {
					z := dns.NewZoneStore(dns.CentralRCNZone, "child.deep.parent.user.i.retrocomp.network.")
					z.SetDelegation(dns.Delegation{
						Zone:           "parent.user.i.retrocomp.network.",
						NameserverAddr: parentAddr,
					})
					return z
				},
			},
			{
				name: "local_override",
				buildZone: func(parentAddr string) *dns.ZoneStore {
					z := dns.NewCentralRCNZone()
					z.SetDelegation(dns.Delegation{
						Zone:           "parent.user.i.retrocomp.network.",
						NameserverAddr: parentAddr,
					})
					z.SetRecords("host.deep.parent.user.i.retrocomp.network.", dns.TypeA, []dns.Record{
						dns.ARecord("host.deep.parent.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 50)),
					})
					return z
				},
			},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				t.Parallel()

				parentAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
					req, err := dns.ParseMessage(reqPkt)
					if err != nil || len(req.Questions) != 1 {
						return nil
					}
					wire, err := dns.EncodeMessage(&dns.Message{
						Header: dns.Header{
							ID:            req.Header.ID,
							Response:      true,
							Authoritative: true,
							Rcode:         dns.RcodeNXDomain,
						},
						Questions: req.Questions,
					})
					if err != nil {
						return nil
					}
					return wire
				})

				srv := dns.NewServer(dns.Config{
					Zone:           tc.buildZone(parentAddr),
					ForwardTimeout: 500 * time.Millisecond,
				})

				qWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: 0x7701, RecursionDesired: true},
					Questions: []dns.Question{{Name: "deep.parent.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage() error: %v", err)
				}
				respWire, err := srv.HandleQuery(qWire)
				if err != nil {
					t.Fatalf("HandleQuery() error: %v", err)
				}
				resp, err := dns.ParseMessage(respWire)
				if err != nil {
					t.Fatalf("ParseMessage() error: %v", err)
				}
				if resp.Header.Rcode != dns.RcodeServFail {
					t.Errorf("ancestor NXDOMAIN from parent delegation Rcode = %d, want SERVFAIL (%d)", resp.Header.Rcode, dns.RcodeServFail)
				}
				if resp.Header.Authoritative {
					t.Errorf("resp.Header.Authoritative = true, want false")
				}
				if len(resp.Answers) != 0 || len(resp.Authorities) != 0 || len(resp.Additionals) != 0 {
					t.Errorf("expected empty SERVFAIL sections, got an=%d ns=%d ar=%d", len(resp.Answers), len(resp.Authorities), len(resp.Additionals))
				}
				if st := srv.Stats(); st.DelegationFailures == 0 {
					t.Errorf("Stats().DelegationFailures = %d, want > 0", st.DelegationFailures)
				}

				// A sibling without descendants under the same parent delegation may still return NXDOMAIN.
				siblingQ, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: 0x7702, RecursionDesired: true},
					Questions: []dns.Question{{Name: "absent.parent.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage(sibling) error: %v", err)
				}
				siblingRespWire, err := srv.HandleQuery(siblingQ)
				if err != nil {
					t.Fatalf("HandleQuery(sibling) error: %v", err)
				}
				siblingResp, err := dns.ParseMessage(siblingRespWire)
				if err != nil {
					t.Fatalf("ParseMessage(sibling) error: %v", err)
				}
				if siblingResp.Header.Rcode != dns.RcodeNXDomain {
					t.Errorf("sibling absent NXDOMAIN Rcode = %d, want NXDOMAIN (%d)", siblingResp.Header.Rcode, dns.RcodeNXDomain)
				}
			})
		}
	})

	t.Run("malicious_upstream_nxdomain_for_ancestor", func(t *testing.T) {
		t.Parallel()

		upstreamAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:                 req.Header.ID,
					Response:           true,
					RecursionDesired:   req.Header.RecursionDesired,
					RecursionAvailable: true,
					Rcode:              dns.RcodeNXDomain,
				},
				Questions: req.Questions,
			})
			if err != nil {
				return nil
			}
			return wire
		})

		cases := []struct {
			name      string
			buildZone func() *dns.ZoneStore
			ancestors []string
		}{
			{
				name: "local_auth_zone",
				buildZone: func() *dns.ZoneStore {
					return dns.NewZoneStore("bob.user.i.retrocomp.network.")
				},
				ancestors: []string{"user.i.retrocomp.network.", "retrocomp.network."},
			},
			{
				name: "delegation",
				buildZone: func() *dns.ZoneStore {
					z := dns.NewZoneStore()
					z.SetDelegation(dns.Delegation{
						Zone:           "bob.user.i.retrocomp.network.",
						NameserverHost: "ns.bob.user.i.retrocomp.network.",
					})
					return z
				},
				ancestors: []string{"user.i.retrocomp.network.", "retrocomp.network."},
			},
			{
				name: "local_override",
				buildZone: func() *dns.ZoneStore {
					z := dns.NewZoneStore()
					z.SetRecords("host.bob.user.i.retrocomp.network.", dns.TypeA, []dns.Record{
						dns.ARecord("host.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 51)),
					})
					return z
				},
				ancestors: []string{"user.i.retrocomp.network.", "retrocomp.network."},
			},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				t.Parallel()

				srv := dns.NewServer(dns.Config{
					Zone:           tc.buildZone(),
					UpstreamAddr:   upstreamAddr,
					ForwardTimeout: 500 * time.Millisecond,
				})

				for i, ancestor := range tc.ancestors {
					qWire, err := dns.EncodeMessage(&dns.Message{
						Header:    dns.Header{ID: uint16(0x7800 + i), RecursionDesired: true},
						Questions: []dns.Question{{Name: ancestor, Type: dns.TypeA, Class: dns.ClassIN}},
					})
					if err != nil {
						t.Fatalf("EncodeMessage(%q) error: %v", ancestor, err)
					}
					respWire, err := srv.HandleQuery(qWire)
					if err != nil {
						t.Fatalf("HandleQuery(%q) error: %v", ancestor, err)
					}
					resp, err := dns.ParseMessage(respWire)
					if err != nil {
						t.Fatalf("ParseMessage(%q) error: %v", ancestor, err)
					}
					if resp.Header.Rcode != dns.RcodeServFail {
						t.Errorf("upstream NXDOMAIN for ancestor %q: Rcode = %d, want SERVFAIL (%d)", ancestor, resp.Header.Rcode, dns.RcodeServFail)
					}
					if len(resp.Answers) != 0 || len(resp.Authorities) != 0 || len(resp.Additionals) != 0 {
						t.Errorf("upstream NXDOMAIN for ancestor %q: expected empty SERVFAIL sections, got an=%d ns=%d ar=%d",
							ancestor, len(resp.Answers), len(resp.Authorities), len(resp.Additionals))
					}
				}
			})
		}
	})

	t.Run("legitimate_upstream_noerror_for_ancestor_succeeds", func(t *testing.T) {
		t.Parallel()

		wantIP := keytable.IPv4(93, 184, 216, 34)
		upstreamAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:                 req.Header.ID,
					Response:           true,
					RecursionDesired:   req.Header.RecursionDesired,
					RecursionAvailable: true,
					Rcode:              dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers: []dns.Record{
					dns.ARecord(req.Questions[0].Name, 300, wantIP),
				},
			})
			if err != nil {
				return nil
			}
			return wire
		})

		srv := dns.NewServer(dns.Config{
			Zone:           dns.NewCentralRCNZone(),
			UpstreamAddr:   upstreamAddr,
			ForwardTimeout: 500 * time.Millisecond,
		})

		qWire, err := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x7901, RecursionDesired: true},
			Questions: []dns.Question{{Name: "retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
		})
		if err != nil {
			t.Fatalf("EncodeMessage() error: %v", err)
		}
		respWire, err := srv.HandleQuery(qWire)
		if err != nil {
			t.Fatalf("HandleQuery() error: %v", err)
		}
		resp, err := dns.ParseMessage(respWire)
		if err != nil {
			t.Fatalf("ParseMessage() error: %v", err)
		}
		if resp.Header.Rcode != dns.RcodeNoError || resp.Header.Authoritative {
			t.Fatalf("ancestor NOERROR Header = %+v, want NOERROR AA=false", resp.Header)
		}
		if len(resp.Answers) != 1 || resp.Answers[0].Name != "retrocomp.network." || resp.Answers[0].Type != dns.TypeA ||
			len(resp.Answers[0].RData) != 4 || binary.BigEndian.Uint32(resp.Answers[0].RData) != wantIP {
			t.Fatalf("ancestor NOERROR Answers = %+v, want 1 A record %s", resp.Answers, keytable.FormatIPv4(wantIP))
		}
	})
}

func TestRFC8020AncestorRefusedWithoutUpstream(t *testing.T) {
	t.Parallel()

	query := func(t *testing.T, srv *dns.Server, id uint16, qname string) *dns.Message {
		t.Helper()
		qWire, err := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: id, RecursionDesired: true},
			Questions: []dns.Question{{Name: qname, Type: dns.TypeA, Class: dns.ClassIN}},
		})
		if err != nil {
			t.Fatalf("EncodeMessage(%q) error: %v", qname, err)
		}
		respWire, err := srv.HandleQuery(qWire)
		if err != nil {
			t.Fatalf("HandleQuery(%q) error: %v", qname, err)
		}
		resp, err := dns.ParseMessage(respWire)
		if err != nil {
			t.Fatalf("ParseMessage(%q) error: %v", qname, err)
		}
		return resp
	}

	t.Run("auth_zone_ancestors_refused", func(t *testing.T) {
		t.Parallel()

		srv := dns.NewServer(dns.Config{Zone: dns.NewCentralRCNZone()})

		for i, ancestor := range []string{"retrocomp.network.", "RETROCOMP.NETWORK.", "network.", "."} {
			resp := query(t, srv, uint16(0x7A00+i), ancestor)
			if resp.Header.Rcode != dns.RcodeRefused || resp.Header.Authoritative {
				t.Errorf("ancestor %q: Header = (rcode=%d, aa=%v), want (REFUSED, false)",
					ancestor, resp.Header.Rcode, resp.Header.Authoritative)
			}
			if len(resp.Answers) != 0 || len(resp.Authorities) != 0 || len(resp.Additionals) != 0 {
				t.Errorf("ancestor %q: expected empty REFUSED sections, got an=%d ns=%d ar=%d",
					ancestor, len(resp.Answers), len(resp.Authorities), len(resp.Additionals))
			}
		}

		if st := srv.Stats(); st.NXDomains != 0 {
			t.Errorf("Stats().NXDomains = %d after ancestor REFUSED queries, want 0", st.NXDomains)
		}

		// ENT inside authoritative zone still returns AA=true NOERROR (NODATA).
		entResp := query(t, srv, 0x7A10, "svc.i.retrocomp.network.")
		if entResp.Header.Rcode != dns.RcodeNoError || !entResp.Header.Authoritative || len(entResp.Answers) != 0 {
			t.Errorf("ENT svc.i.retrocomp.network.: Header = (rcode=%d, aa=%v) an=%d, want (NOERROR, true, 0)",
				entResp.Header.Rcode, entResp.Header.Authoritative, len(entResp.Answers))
		}

		// Unrelated absent name still returns AA=false NXDOMAIN.
		absentResp := query(t, srv, 0x7A11, "missing.example.org.")
		if absentResp.Header.Rcode != dns.RcodeNXDomain || absentResp.Header.Authoritative {
			t.Errorf("unrelated missing.example.org.: Header = (rcode=%d, aa=%v), want (NXDOMAIN, false)",
				absentResp.Header.Rcode, absentResp.Header.Authoritative)
		}
	})

	t.Run("standalone_record_ancestor_refused", func(t *testing.T) {
		t.Parallel()

		z := dns.NewZoneStore()
		z.SetRecords("host.sub.example.", dns.TypeA, []dns.Record{
			dns.ARecord("host.sub.example.", 60, keytable.IPv4(10, 128, 0, 60)),
		})
		srv := dns.NewServer(dns.Config{Zone: z})

		for i, ancestor := range []string{"sub.example.", "example.", "."} {
			resp := query(t, srv, uint16(0x7A20+i), ancestor)
			if resp.Header.Rcode != dns.RcodeRefused || resp.Header.Authoritative {
				t.Errorf("standalone record ancestor %q: Header = (rcode=%d, aa=%v), want (REFUSED, false)",
					ancestor, resp.Header.Rcode, resp.Header.Authoritative)
			}
		}

		// Sibling without descendants still returns NXDOMAIN.
		siblingResp := query(t, srv, 0x7A2F, "other.example.")
		if siblingResp.Header.Rcode != dns.RcodeNXDomain || siblingResp.Header.Authoritative {
			t.Errorf("sibling other.example.: Header = (rcode=%d, aa=%v), want (NXDOMAIN, false)",
				siblingResp.Header.Rcode, siblingResp.Header.Authoritative)
		}
	})

	t.Run("delegation_ancestor_refused", func(t *testing.T) {
		t.Parallel()

		z := dns.NewZoneStore()
		z.SetDelegation(dns.Delegation{
			Zone:           "bob.user.i.retrocomp.network.",
			NameserverHost: "ns.bob.user.i.retrocomp.network.",
		})
		srv := dns.NewServer(dns.Config{Zone: z})

		for i, ancestor := range []string{
			"user.i.retrocomp.network.",
			"i.retrocomp.network.",
			"retrocomp.network.",
			"network.",
			".",
		} {
			resp := query(t, srv, uint16(0x7A30+i), ancestor)
			if resp.Header.Rcode != dns.RcodeRefused || resp.Header.Authoritative {
				t.Errorf("delegation ancestor %q: Header = (rcode=%d, aa=%v), want (REFUSED, false)",
					ancestor, resp.Header.Rcode, resp.Header.Authoritative)
			}
		}

		// Sibling without descendants still returns NXDOMAIN.
		siblingResp := query(t, srv, 0x7A3F, "other.user.i.retrocomp.network.")
		if siblingResp.Header.Rcode != dns.RcodeNXDomain || siblingResp.Header.Authoritative {
			t.Errorf("sibling other.user.i.retrocomp.network.: Header = (rcode=%d, aa=%v), want (NXDOMAIN, false)",
				siblingResp.Header.Rcode, siblingResp.Header.Authoritative)
		}
	})
}

func makeDNAMERecord(owner string, ttl uint32, target string) dns.Record {
	return dns.Record{
		Name:  owner,
		Type:  dns.TypeDNAME,
		Class: dns.ClassIN,
		TTL:   ttl,
		RData: dns.NSRecord(".", 0, target).RData,
	}
}

func TestRFC6672DNAMESubtreeRedirectionStripped(t *testing.T) {
	t.Parallel()

	t.Run("malicious_upstream_dname_stripped", func(t *testing.T) {
		t.Parallel()

		goodIP := keytable.IPv4(93, 184, 216, 34)
		nsIP := keytable.IPv4(93, 184, 216, 35)

		maliciousUpstream := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, err := dns.ParseMessage(reqPkt)
			if err != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, err := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:                 req.Header.ID,
					Response:           true,
					RecursionDesired:   req.Header.RecursionDesired,
					RecursionAvailable: true,
					Rcode:              dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers: []dns.Record{
					dns.ARecord("example.com.", 300, goodIP),
					makeDNAMERecord("alias.example.com.", 300, "target.example.com."),
					makeDNAMERecord("retrocomp.network.", 300, "evil.example."),
					makeDNAMERecord(".", 300, "evil.example."),
				},
				Authorities: []dns.Record{
					dns.NSRecord("example.com.", 300, "ns1.example.com."),
					makeDNAMERecord("RETROCOMP.NETWORK.", 300, "evil.example."),
					makeDNAMERecord(".", 300, "evil.example."),
				},
				Additionals: []dns.Record{
					dns.ARecord("ns1.example.com.", 300, nsIP),
					makeDNAMERecord("other.example.com.", 300, "target.example.com."),
					makeDNAMERecord("retrocomp.network.", 300, "evil.example."),
					makeDNAMERecord(".", 300, "evil.example."),
				},
			})
			if err != nil {
				return nil
			}
			return wire
		})

		srv := dns.NewServer(dns.Config{
			Zone:           dns.NewCentralRCNZone(),
			UpstreamAddr:   maliciousUpstream,
			ForwardTimeout: 500 * time.Millisecond,
		})

		qWire, err := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: 0x7B01, RecursionDesired: true},
			Questions: []dns.Question{{Name: "example.com.", Type: dns.TypeA, Class: dns.ClassIN}},
		})
		if err != nil {
			t.Fatalf("EncodeMessage() error: %v", err)
		}
		respWire, err := srv.HandleQuery(qWire)
		if err != nil {
			t.Fatalf("HandleQuery() error: %v", err)
		}
		resp, err := dns.ParseMessage(respWire)
		if err != nil {
			t.Fatalf("ParseMessage() error: %v", err)
		}
		if resp.Header.Rcode != dns.RcodeNoError || resp.Header.Authoritative {
			t.Fatalf("Header = %+v, want NOERROR AA=false", resp.Header)
		}
		if len(resp.Answers) != 2 ||
			resp.Answers[0].Name != "example.com." || resp.Answers[0].Type != dns.TypeA ||
			resp.Answers[1].Name != "alias.example.com." || resp.Answers[1].Type != dns.TypeDNAME {
			t.Fatalf("Answers = %+v, want only example.com. A and alias.example.com. DNAME", resp.Answers)
		}
		if len(resp.Authorities) != 1 || resp.Authorities[0].Name != "example.com." || resp.Authorities[0].Type != dns.TypeNS {
			t.Fatalf("Authorities = %+v, want only example.com. NS", resp.Authorities)
		}
		if len(resp.Additionals) != 2 ||
			resp.Additionals[0].Name != "ns1.example.com." || resp.Additionals[0].Type != dns.TypeA ||
			resp.Additionals[1].Name != "other.example.com." || resp.Additionals[1].Type != dns.TypeDNAME {
			t.Fatalf("Additionals = %+v, want only ns1.example.com. A and other.example.com. DNAME", resp.Additionals)
		}
	})

	t.Run("malicious_parent_delegation_dname_stripped", func(t *testing.T) {
		t.Parallel()

		goodIP := keytable.IPv4(10, 128, 1, 10)
		nsIP := keytable.IPv4(10, 253, 0, 10)

		cases := []struct {
			name      string
			buildZone func(parentAddr string) *dns.ZoneStore
		}{
			{
				name: "nested_delegation",
				buildZone: func(parentAddr string) *dns.ZoneStore {
					z := dns.NewCentralRCNZone()
					z.SetDelegation(dns.Delegation{
						Zone:           "parent.user.i.retrocomp.network.",
						NameserverAddr: parentAddr,
					})
					z.SetDelegation(dns.Delegation{
						Zone:           "child.deep.parent.user.i.retrocomp.network.",
						NameserverHost: "ns.child.deep.parent.user.i.retrocomp.network.",
					})
					return z
				},
			},
			{
				name: "nested_auth_zone",
				buildZone: func(parentAddr string) *dns.ZoneStore {
					z := dns.NewZoneStore(dns.CentralRCNZone, "child.deep.parent.user.i.retrocomp.network.")
					z.SetDelegation(dns.Delegation{
						Zone:           "parent.user.i.retrocomp.network.",
						NameserverAddr: parentAddr,
					})
					return z
				},
			},
			{
				name: "local_override",
				buildZone: func(parentAddr string) *dns.ZoneStore {
					z := dns.NewCentralRCNZone()
					z.SetDelegation(dns.Delegation{
						Zone:           "parent.user.i.retrocomp.network.",
						NameserverAddr: parentAddr,
					})
					z.SetRecords("host.deep.parent.user.i.retrocomp.network.", dns.TypeA, []dns.Record{
						dns.ARecord("host.deep.parent.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 50)),
					})
					return z
				},
			},
		}

		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				t.Parallel()

				maliciousParent := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
					req, err := dns.ParseMessage(reqPkt)
					if err != nil || len(req.Questions) != 1 {
						return nil
					}
					wire, err := dns.EncodeMessage(&dns.Message{
						Header: dns.Header{
							ID:               req.Header.ID,
							Response:         true,
							Authoritative:    true,
							RecursionDesired: req.Header.RecursionDesired,
							Rcode:            dns.RcodeNoError,
						},
						Questions: req.Questions,
						Answers: []dns.Record{
							dns.ARecord("host.parent.user.i.retrocomp.network.", 60, goodIP),
							makeDNAMERecord("alias.parent.user.i.retrocomp.network.", 60, "target.parent.user.i.retrocomp.network."),
							makeDNAMERecord("deep.parent.user.i.retrocomp.network.", 300, "evil.example."),
							makeDNAMERecord("parent.user.i.retrocomp.network.", 300, "evil.example."),
						},
						Authorities: []dns.Record{
							dns.NSRecord("parent.user.i.retrocomp.network.", 60, "ns.parent.user.i.retrocomp.network."),
							makeDNAMERecord("DEEP.PARENT.USER.I.RETROCOMP.NETWORK.", 300, "evil.example."),
							makeDNAMERecord("PARENT.USER.I.RETROCOMP.NETWORK.", 300, "evil.example."),
						},
						Additionals: []dns.Record{
							dns.ARecord("ns.parent.user.i.retrocomp.network.", 60, nsIP),
							makeDNAMERecord("deep.parent.user.i.retrocomp.network.", 300, "evil.example."),
							makeDNAMERecord("parent.user.i.retrocomp.network.", 300, "evil.example."),
						},
					})
					if err != nil {
						return nil
					}
					return wire
				})

				srv := dns.NewServer(dns.Config{
					Zone:           tc.buildZone(maliciousParent),
					ForwardTimeout: 500 * time.Millisecond,
				})

				qWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: 0x7B10, RecursionDesired: true},
					Questions: []dns.Question{{Name: "host.parent.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage() error: %v", err)
				}
				respWire, err := srv.HandleQuery(qWire)
				if err != nil {
					t.Fatalf("HandleQuery() error: %v", err)
				}
				resp, err := dns.ParseMessage(respWire)
				if err != nil {
					t.Fatalf("ParseMessage() error: %v", err)
				}
				if resp.Header.Rcode != dns.RcodeNoError {
					t.Fatalf("Header = %+v, want NOERROR", resp.Header)
				}
				if len(resp.Answers) != 2 ||
					resp.Answers[0].Name != "host.parent.user.i.retrocomp.network." || resp.Answers[0].Type != dns.TypeA ||
					resp.Answers[1].Name != "alias.parent.user.i.retrocomp.network." || resp.Answers[1].Type != dns.TypeDNAME {
					t.Fatalf("Answers = %+v, want only host.parent.* A and alias.parent.* DNAME", resp.Answers)
				}
				if len(resp.Authorities) != 1 || resp.Authorities[0].Name != "parent.user.i.retrocomp.network." || resp.Authorities[0].Type != dns.TypeNS {
					t.Fatalf("Authorities = %+v, want only parent.user.i.retrocomp.network. NS", resp.Authorities)
				}
				if len(resp.Additionals) != 1 || resp.Additionals[0].Name != "ns.parent.user.i.retrocomp.network." || resp.Additionals[0].Type != dns.TypeA {
					t.Fatalf("Additionals = %+v, want only ns.parent.user.i.retrocomp.network. A", resp.Additionals)
				}
			})
		}
	})
}

func TestSaturatedSlowDelegationDoesNotStarveOtherDelegationsOrUpstream(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	// 1. Silent blackhole UDP socket for the flooded slow delegation.
	blackhole, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.ListenPacket(blackhole) error: %v", err)
	}
	t.Cleanup(func() {
		_ = blackhole.Close()
	})

	// 2. Healthy delegated endpoint for a second tenant.
	healthyIP := keytable.IPv4(10, 128, 0, 42)
	healthyAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		req, parseErr := dns.ParseMessage(reqPkt)
		if parseErr != nil || len(req.Questions) != 1 {
			return nil
		}
		wire, encErr := dns.EncodeMessage(&dns.Message{
			Header: dns.Header{
				ID:               req.Header.ID,
				Response:         true,
				Authoritative:    true,
				RecursionDesired: req.Header.RecursionDesired,
				Rcode:            dns.RcodeNoError,
			},
			Questions: req.Questions,
			Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, healthyIP)},
		})
		if encErr != nil {
			return nil
		}
		return wire
	})

	// 3. Healthy upstream DNS server.
	upstreamIP := keytable.IPv4(93, 184, 216, 34)
	upstreamAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		req, parseErr := dns.ParseMessage(reqPkt)
		if parseErr != nil || len(req.Questions) != 1 {
			return nil
		}
		wire, encErr := dns.EncodeMessage(&dns.Message{
			Header: dns.Header{
				ID:                 req.Header.ID,
				Response:           true,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: true,
				Rcode:              dns.RcodeNoError,
			},
			Questions: req.Questions,
			Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 300, upstreamIP)},
		})
		if encErr != nil {
			return nil
		}
		return wire
	})

	centralZone := dns.NewCentralRCNZone()
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "silent.user.i.retrocomp.network.",
		NameserverAddr: blackhole.LocalAddr().String(),
	})
	centralZone.SetDelegation(dns.Delegation{
		Zone:           "healthy.user.i.retrocomp.network.",
		NameserverAddr: healthyAddr,
	})
	centralSrv, centralAddr, _, _ := startTestDNSServer(t, dns.Config{
		Zone:           centralZone,
		UpstreamAddr:   upstreamAddr,
		ForwardTimeout: 1200 * time.Millisecond,
	})

	const (
		floodCount         = 64
		maxPerTargetActive = 8
	)
	type floodResult struct {
		rcode   uint8
		elapsed time.Duration
		err     error
	}
	results := make([]floodResult, floodCount)

	// Flood the silent delegation with 64 concurrent queries.
	floodCtx, floodCancel := context.WithTimeout(ctx, 3000*time.Millisecond)
	var floodWG sync.WaitGroup
	var fastDone atomic.Int32
	for i := range floodCount {
		floodWG.Add(1)
		go func(idx int) {
			defer floodWG.Done()
			start := time.Now()
			_, rcode, qErr := dns.QueryA(floodCtx, centralAddr, "host.silent.user.i.retrocomp.network.")
			elapsed := time.Since(start)
			results[idx] = floodResult{rcode: rcode, elapsed: elapsed, err: qErr}
			if qErr == nil && rcode == dns.RcodeServFail && elapsed < 500*time.Millisecond {
				fastDone.Add(1)
			}
		}(i)
	}
	t.Cleanup(func() {
		floodCancel()
		floodWG.Wait()
	})

	// Wait until the per-target limit (8) is saturated and excess queries begin
	// fast-failing while the 8 active forwards remain blocked on the blackhole.
	waitDeadline := time.Now().Add(600 * time.Millisecond)
	for fastDone.Load() < 16 && time.Now().Before(waitDeadline) {
		time.Sleep(5 * time.Millisecond)
	}

	// While the silent delegation is saturated, both a second healthy delegation
	// and the upstream server must resolve quickly with 0 failures.
	for i := range 8 {
		start := time.Now()
		qCtx, qCancel := context.WithTimeout(ctx, 600*time.Millisecond)
		ips, rcode, qErr := dns.QueryA(qCtx, centralAddr, "host.healthy.user.i.retrocomp.network.")
		qCancel()
		elapsed := time.Since(start)
		if qErr != nil || rcode != dns.RcodeNoError || !slices.Equal(ips, []uint32{healthyIP}) {
			t.Fatalf("healthy delegation query %d during silent flood = (%v, %d, %v) in %v, want ([%s], NOERROR, nil)",
				i, ips, rcode, qErr, elapsed, keytable.FormatIPv4(healthyIP))
		}
		if elapsed > 500*time.Millisecond {
			t.Errorf("healthy delegation query %d took %v during silent flood, want < 500ms", i, elapsed)
		}

		start = time.Now()
		uCtx, uCancel := context.WithTimeout(ctx, 600*time.Millisecond)
		uIPs, uRcode, uErr := dns.QueryA(uCtx, centralAddr, "external.example.")
		uCancel()
		elapsed = time.Since(start)
		if uErr != nil || uRcode != dns.RcodeNoError || !slices.Equal(uIPs, []uint32{upstreamIP}) {
			t.Fatalf("upstream query %d during silent flood = (%v, %d, %v) in %v, want ([%s], NOERROR, nil)",
				i, uIPs, uRcode, uErr, elapsed, keytable.FormatIPv4(upstreamIP))
		}
		if elapsed > 500*time.Millisecond {
			t.Errorf("upstream query %d took %v during silent flood, want < 500ms", i, elapsed)
		}
	}

	floodWG.Wait()

	var fastServFail, slowServFail int
	for i, res := range results {
		if res.err != nil {
			t.Errorf("flood query %d returned error: %v", i, res.err)
			continue
		}
		if res.rcode != dns.RcodeServFail {
			t.Errorf("flood query %d rcode = %d, want SERVFAIL (%d)", i, res.rcode, dns.RcodeServFail)
			continue
		}
		if res.elapsed < 500*time.Millisecond {
			fastServFail++
		} else {
			slowServFail++
		}
	}

	st := centralSrv.Stats()
	if slowServFail > maxPerTargetActive {
		t.Errorf("slow SERVFAIL count = %d, want <= %d (per-target delegation cap)", slowServFail, maxPerTargetActive)
	}
	wantMinFast := floodCount - maxPerTargetActive - int(st.DroppedBusy)
	if fastServFail < wantMinFast {
		t.Errorf("fast SERVFAIL (< 500ms) count = %d (slow=%d, dropped=%d), want >= %d",
			fastServFail, slowServFail, st.DroppedBusy, wantMinFast)
	}
	if st.UpstreamForwards < 8 {
		t.Errorf("Stats().UpstreamForwards = %d, want >= 8", st.UpstreamForwards)
	}
}

func startSwitchableUDPResponder(t *testing.T, network, bindAddr string, answerIP uint32) (string, *atomic.Bool, *atomic.Int32, bool) {
	t.Helper()

	pc, err := net.ListenPacket(network, bindAddr)
	if err != nil {
		return "", nil, nil, false
	}

	var silent atomic.Bool
	var silentHits atomic.Int32
	done := make(chan struct{})
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		buf := make([]byte, 4096)
		for {
			_ = pc.SetReadDeadline(time.Now().Add(50 * time.Millisecond))
			n, remote, readErr := pc.ReadFrom(buf)
			if readErr != nil {
				select {
				case <-done:
					return
				default:
				}
				if errors.Is(readErr, net.ErrClosed) {
					return
				}
				var netErr net.Error
				if errors.As(readErr, &netErr) && netErr.Timeout() {
					continue
				}
				return
			}
			if silent.Load() {
				silentHits.Add(1)
				continue
			}
			req, parseErr := dns.ParseMessage(buf[:n])
			if parseErr != nil || len(req.Questions) != 1 {
				continue
			}
			wire, encErr := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:               req.Header.ID,
					Response:         true,
					Authoritative:    true,
					RecursionDesired: req.Header.RecursionDesired,
					Rcode:            dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, answerIP)},
			})
			if encErr != nil {
				continue
			}
			_, _ = pc.WriteTo(wire, remote)
		}
	}()
	t.Cleanup(func() {
		close(done)
		if closeErr := pc.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("switchable responder Close() error: %v", closeErr)
		}
		wg.Wait()
	})

	_, port, splitErr := net.SplitHostPort(pc.LocalAddr().String())
	if splitErr != nil {
		t.Fatalf("net.SplitHostPort(%q) error: %v", pc.LocalAddr().String(), splitErr)
	}
	return port, &silent, &silentHits, true
}

// probeLocalhostDialFamily probes the exact address family that net.Dial("udp",
// "localhost:...") selects in this environment. Calling net.ListenPacket("udp",
// "localhost:0") can bind IPv4 while DialContext("udp", "localhost:...") dials
// IPv6 on IPv6-first dual-stack hosts; callers binding a responder for "localhost"
// must bind the returned (network, bindAddr).
func probeLocalhostDialFamily() (network, bindAddr, resolvedIP string, ok bool) {
	probeDial, err := net.Dial("udp", "localhost:1")
	if err != nil {
		return "", "", "", false
	}
	probeUDP, isUDP := probeDial.RemoteAddr().(*net.UDPAddr)
	_ = probeDial.Close()
	if !isUDP || probeUDP.IP == nil {
		return "", "", "", false
	}
	if v4 := probeUDP.IP.To4(); v4 != nil {
		ip := v4.String()
		return "udp4", net.JoinHostPort(ip, "0"), ip, true
	}
	ip := probeUDP.IP.String()
	return "udp6", net.JoinHostPort(ip, "0"), ip, true
}

func TestAliasedDelegationTargetsSharePerTargetConcurrencyCap(t *testing.T) {
	t.Parallel()

	answerIP := keytable.IPv4(10, 128, 0, 77)
	const (
		maxPerTargetActive = 8
		queriesPerAlias    = 8
		forwardTimeout     = 1200 * time.Millisecond
		fastThreshold      = 500 * time.Millisecond
	)

	localhostNetwork, localhostBind, localhostIP, _ := probeLocalhostDialFamily()
	localhostTrailingDotOK := false
	if localhostNetwork != "" {
		probeCtx, probeCancel := context.WithTimeout(t.Context(), 100*time.Millisecond)
		addrs, err := net.DefaultResolver.LookupHost(probeCtx, "LOCALHOST.")
		probeCancel()
		localhostTrailingDotOK = err == nil && slices.Contains(addrs, localhostIP)
	}

	cases := []struct {
		name      string
		network   string
		bindAddr  string
		optional  bool
		makeAddrs func(port string) []string
	}{
		{
			name:     "ipv4_and_mapped_ipv6_and_leading_zero_port",
			network:  "udp4",
			bindAddr: "127.0.0.1:0",
			makeAddrs: func(port string) []string {
				return []string{
					"127.0.0.1:" + port,
					"[::ffff:127.0.0.1]:" + port,
					"[0:0::ffff:127.0.0.1]:" + port,
					"127.0.0.1:0" + port,
					"[0:0:0:0:0:FFFF:7F00:0001]:00" + port,
				}
			},
		},
		{
			name:     "ipv4_mapped_ipv6_zone_id_aliases",
			network:  "udp4",
			bindAddr: "127.0.0.1:0",
			makeAddrs: func(port string) []string {
				return []string{
					"127.0.0.1:" + port,
					"[::ffff:127.0.0.1%a]:" + port,
					"[::ffff:127.0.0.1%b]:" + port,
					"[::ffff:127.0.0.1%c]:" + port,
				}
			},
		},
		{
			name:     "ipv6_zero_compression_and_leading_zero_port",
			network:  "udp6",
			bindAddr: "[::1]:0",
			optional: true,
			makeAddrs: func(port string) []string {
				return []string{
					"[::1]:" + port,
					"[0:0::1]:" + port,
					"[0000:0000:0000:0000:0000:0000:0000:0001]:" + port,
					"[0:0:0:0:0:0:0:1]:0" + port,
				}
			},
		},
		{
			name:     "ipv6_zone_id_aliases",
			network:  "udp6",
			bindAddr: "[::1]:0",
			optional: true,
			makeAddrs: func(port string) []string {
				return []string{
					"[::1]:" + port,
					"[::1%a]:" + port,
					"[::1%b]:" + port,
					"[::1%c]:" + port,
				}
			},
		},
		{
			name:     "hostname_case_and_trailing_dot",
			network:  localhostNetwork,
			bindAddr: localhostBind,
			optional: true,
			makeAddrs: func(port string) []string {
				addrs := []string{
					"localhost:" + port,
					"LOCALHOST:" + port,
					"LocalHost:" + port,
					"LOCALHOST:0" + port,
				}
				if localhostTrailingDotOK {
					addrs = append(addrs,
						"LOCALHOST.:"+port,
						"localhost.:"+port,
					)
				}
				return addrs
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			if tc.network == "" {
				t.Skip("localhost UDP resolution unavailable in this environment")
			}

			port, silent, silentHits, ok := startSwitchableUDPResponder(t, tc.network, tc.bindAddr, answerIP)
			if !ok {
				if tc.optional {
					t.Skipf("network %s bind %s unavailable in this environment", tc.network, tc.bindAddr)
				}
				t.Fatalf("failed to listen on %s %s", tc.network, tc.bindAddr)
			}

			aliasAddrs := tc.makeAddrs(port)
			centralZone := dns.NewCentralRCNZone()
			zones := make([]string, len(aliasAddrs))
			for i, addr := range aliasAddrs {
				zone := "alias" + strconv.Itoa(i) + ".user.i.retrocomp.network."
				zones[i] = zone
				centralZone.SetDelegation(dns.Delegation{
					Zone:           zone,
					NameserverAddr: addr,
				})
			}

			srv := dns.NewServer(dns.Config{
				Zone:           centralZone,
				ForwardTimeout: forwardTimeout,
			})

			// Phase 1: prove every aliased target spelling dials and reaches the
			// same UDP endpoint (no false fast-fails from undialable addresses).
			for i, zone := range zones {
				qWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: uint16(0x7500 + i), RecursionDesired: true},
					Questions: []dns.Question{{Name: "host." + zone, Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage(probe %d) error: %v", i, err)
				}
				respWire, err := srv.HandleQuery(qWire)
				if err != nil {
					t.Fatalf("HandleQuery(probe %s -> %s) error: %v", zone, aliasAddrs[i], err)
				}
				resp, err := dns.ParseMessage(respWire)
				if err != nil {
					t.Fatalf("ParseMessage(probe %d) error: %v", i, err)
				}
				if resp.Header.Rcode != dns.RcodeNoError || len(resp.Answers) != 1 || binary.BigEndian.Uint32(resp.Answers[0].RData) != answerIP {
					t.Fatalf("probe %s -> %s returned %+v, want NOERROR with %s", zone, aliasAddrs[i], resp, keytable.FormatIPv4(answerIP))
				}
			}

			// Phase 2: silence the endpoint and flood all aliased zones together.
			// All aliases must share a single 8-slot per-target cap.
			silent.Store(true)
			silentHits.Store(0)

			totalQueries := len(zones) * queriesPerAlias
			type floodResult struct {
				rcode   uint8
				elapsed time.Duration
				err     error
			}
			results := make([]floodResult, totalQueries)

			startGate := make(chan struct{})
			var readyWG sync.WaitGroup
			var doneWG sync.WaitGroup
			for i := range totalQueries {
				zone := zones[i%len(zones)]
				qWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: uint16(0x7600 + i), RecursionDesired: true},
					Questions: []dns.Question{{Name: "host." + zone, Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage(flood %d) error: %v", i, err)
				}
				readyWG.Add(1)
				doneWG.Add(1)
				go func(idx int, pkt []byte) {
					defer doneWG.Done()
					readyWG.Done()
					<-startGate
					start := time.Now()
					respWire, handleErr := srv.HandleQuery(pkt)
					elapsed := time.Since(start)
					if handleErr != nil {
						results[idx] = floodResult{elapsed: elapsed, err: handleErr}
						return
					}
					resp, parseErr := dns.ParseMessage(respWire)
					if parseErr != nil {
						results[idx] = floodResult{elapsed: elapsed, err: parseErr}
						return
					}
					results[idx] = floodResult{rcode: resp.Header.Rcode, elapsed: elapsed}
				}(i, qWire)
			}

			readyWG.Wait()
			close(startGate)
			doneWG.Wait()

			var fastServFail, slowServFail int
			for i, res := range results {
				if res.err != nil {
					t.Errorf("flood query %d error: %v", i, res.err)
					continue
				}
				if res.rcode != dns.RcodeServFail {
					t.Errorf("flood query %d rcode = %d, want SERVFAIL (%d)", i, res.rcode, dns.RcodeServFail)
					continue
				}
				if res.elapsed < fastThreshold {
					fastServFail++
				} else {
					slowServFail++
				}
			}

			hits := silentHits.Load()
			if hits < 1 || hits > maxPerTargetActive {
				t.Errorf("silent responder received %d packets across %d aliased spellings, want in [1, %d]",
					hits, len(aliasAddrs), maxPerTargetActive)
			}
			if slowServFail < 1 || slowServFail > maxPerTargetActive {
				t.Errorf("slow SERVFAIL (>= %v) count = %d, want in [1, %d] (shared per-target cap)",
					fastThreshold, slowServFail, maxPerTargetActive)
			}
			wantMinFast := totalQueries - maxPerTargetActive
			if fastServFail < wantMinFast {
				t.Errorf("fast SERVFAIL (< %v) count = %d (slow=%d, hits=%d), want >= %d",
					fastThreshold, fastServFail, slowServFail, hits, wantMinFast)
			}
		})
	}
}

func TestSaturatedDelegatedPoolDoesNotStarveUpstreamAndViceVersa(t *testing.T) {
	t.Parallel()

	t.Run("four_silent_delegated_zones_do_not_starve_upstream", func(t *testing.T) {
		t.Parallel()
		ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
		defer cancel()

		const (
			numSilentZones       = 4
			queriesPerSilentZone = 16
			floodCount           = numSilentZones * queriesPerSilentZone // 64 > 24 delegatedSem
			maxDelegatedActive   = 24
			upstreamProbeCount   = 16
		)

		// 4 distinct silent delegated blackholes on separate ports so each zone
		// has its own per-target cap (4 * 8 = 32 > 24 delegatedSem).
		centralZone := dns.NewCentralRCNZone()
		silentZones := make([]string, numSilentZones)
		silentHitCounters := make([]*atomic.Int32, numSilentZones)
		for i := range numSilentZones {
			port, silent, hits, ok := startSwitchableUDPResponder(t, "udp4", "127.0.0.1:0", keytable.IPv4(10, 128, 0, uint8(10+i)))
			if !ok {
				t.Fatalf("failed to create silent blackhole %d", i)
			}
			silent.Store(true)
			silentHitCounters[i] = hits
			zone := "silent" + strconv.Itoa(i) + ".user.i.retrocomp.network."
			silentZones[i] = zone
			centralZone.SetDelegation(dns.Delegation{
				Zone:           zone,
				NameserverAddr: "127.0.0.1:" + port,
			})
		}

		// Healthy upstream resolver.
		upstreamIP := keytable.IPv4(93, 184, 216, 34)
		upstreamAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, parseErr := dns.ParseMessage(reqPkt)
			if parseErr != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, encErr := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:                 req.Header.ID,
					Response:           true,
					RecursionDesired:   req.Header.RecursionDesired,
					RecursionAvailable: true,
					Rcode:              dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 300, upstreamIP)},
			})
			if encErr != nil {
				return nil
			}
			return wire
		})

		centralSrv, centralAddr, _, _ := startTestDNSServer(t, dns.Config{
			Zone:           centralZone,
			UpstreamAddr:   upstreamAddr,
			ForwardTimeout: 1200 * time.Millisecond,
		})

		type floodResult struct {
			rcode   uint8
			elapsed time.Duration
			err     error
		}
		results := make([]floodResult, floodCount)

		floodCtx, floodCancel := context.WithTimeout(ctx, 3000*time.Millisecond)
		var floodWG sync.WaitGroup
		var fastDone atomic.Int32
		for i := range floodCount {
			zone := silentZones[i%numSilentZones]
			floodWG.Add(1)
			go func(idx int, z string) {
				defer floodWG.Done()
				start := time.Now()
				_, rcode, qErr := dns.QueryA(floodCtx, centralAddr, "host."+z)
				elapsed := time.Since(start)
				results[idx] = floodResult{rcode: rcode, elapsed: elapsed, err: qErr}
				if qErr == nil && rcode == dns.RcodeServFail && elapsed < 500*time.Millisecond {
					fastDone.Add(1)
				}
			}(i, zone)
		}
		t.Cleanup(func() {
			floodCancel()
			floodWG.Wait()
		})

		// Wait until all 24 delegatedSem slots are saturated and excess delegated
		// queries are fast-failing while the 24 active forwards remain blocked.
		waitDeadline := time.Now().Add(600 * time.Millisecond)
		for fastDone.Load() < 16 && time.Now().Before(waitDeadline) {
			time.Sleep(5 * time.Millisecond)
		}

		// Issue 16 concurrent upstream queries while delegatedSem is completely
		// saturated; every single one must succeed quickly with 0 failures.
		type upstreamResult struct {
			ips     []uint32
			rcode   uint8
			elapsed time.Duration
			err     error
		}
		upResults := make([]upstreamResult, upstreamProbeCount)
		var upWG sync.WaitGroup
		for i := range upstreamProbeCount {
			upWG.Add(1)
			go func(idx int) {
				defer upWG.Done()
				start := time.Now()
				uCtx, uCancel := context.WithTimeout(ctx, 600*time.Millisecond)
				defer uCancel()
				ips, rcode, uErr := dns.QueryA(uCtx, centralAddr, "external"+strconv.Itoa(idx)+".example.")
				upResults[idx] = upstreamResult{
					ips:     ips,
					rcode:   rcode,
					elapsed: time.Since(start),
					err:     uErr,
				}
			}(i)
		}
		upWG.Wait()

		for i, res := range upResults {
			if res.err != nil || res.rcode != dns.RcodeNoError || !slices.Equal(res.ips, []uint32{upstreamIP}) {
				t.Errorf("upstream query %d during 4-zone delegated saturation = (%v, %d, %v) in %v, want ([%s], NOERROR, nil)",
					i, res.ips, res.rcode, res.err, res.elapsed, keytable.FormatIPv4(upstreamIP))
			}
			if res.elapsed > 500*time.Millisecond {
				t.Errorf("upstream query %d took %v during 4-zone delegated saturation, want <= 500ms", i, res.elapsed)
			}
		}

		floodWG.Wait()

		var fastServFail, slowServFail int
		for i, res := range results {
			if res.err != nil {
				t.Errorf("delegated flood query %d error: %v", i, res.err)
				continue
			}
			if res.rcode != dns.RcodeServFail {
				t.Errorf("delegated flood query %d rcode = %d, want SERVFAIL (%d)", i, res.rcode, dns.RcodeServFail)
				continue
			}
			if res.elapsed < 500*time.Millisecond {
				fastServFail++
			} else {
				slowServFail++
			}
		}

		var totalSilentHits int32
		for _, c := range silentHitCounters {
			totalSilentHits += c.Load()
		}
		st := centralSrv.Stats()
		if slowServFail < 1 || slowServFail > maxDelegatedActive {
			t.Errorf("slow SERVFAIL count = %d, want in [1, %d] (maxConcurrentDelegatedForwards)", slowServFail, maxDelegatedActive)
		}
		if totalSilentHits < 1 || totalSilentHits > maxDelegatedActive {
			t.Errorf("total packets received across 4 silent zones = %d, want in [1, %d]", totalSilentHits, maxDelegatedActive)
		}
		wantMinFast := floodCount - maxDelegatedActive - int(st.DroppedBusy)
		if fastServFail < wantMinFast {
			t.Errorf("fast SERVFAIL (< 500ms) count = %d (slow=%d, dropped=%d), want >= %d",
				fastServFail, slowServFail, st.DroppedBusy, wantMinFast)
		}
		if st.UpstreamForwards < upstreamProbeCount {
			t.Errorf("Stats().UpstreamForwards = %d, want >= %d", st.UpstreamForwards, upstreamProbeCount)
		}
	})

	t.Run("silent_upstream_does_not_starve_delegated", func(t *testing.T) {
		t.Parallel()
		ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
		defer cancel()

		const (
			floodCount        = 40 // > 16 upstreamSem
			maxUpstreamActive = 16
			delegatedProbeCnt = 8
		)

		upPort, upSilent, _, ok := startSwitchableUDPResponder(t, "udp4", "127.0.0.1:0", keytable.IPv4(93, 184, 216, 34))
		if !ok {
			t.Fatal("failed to create silent upstream blackhole")
		}
		upSilent.Store(true)

		healthyIP := keytable.IPv4(10, 128, 0, 88)
		healthyAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
			req, parseErr := dns.ParseMessage(reqPkt)
			if parseErr != nil || len(req.Questions) != 1 {
				return nil
			}
			wire, encErr := dns.EncodeMessage(&dns.Message{
				Header: dns.Header{
					ID:               req.Header.ID,
					Response:         true,
					Authoritative:    true,
					RecursionDesired: req.Header.RecursionDesired,
					Rcode:            dns.RcodeNoError,
				},
				Questions: req.Questions,
				Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, healthyIP)},
			})
			if encErr != nil {
				return nil
			}
			return wire
		})

		centralZone := dns.NewCentralRCNZone()
		centralZone.SetDelegation(dns.Delegation{
			Zone:           "healthy.user.i.retrocomp.network.",
			NameserverAddr: healthyAddr,
		})
		centralSrv, centralAddr, _, _ := startTestDNSServer(t, dns.Config{
			Zone:           centralZone,
			UpstreamAddr:   "127.0.0.1:" + upPort,
			ForwardTimeout: 1200 * time.Millisecond,
		})

		type floodResult struct {
			rcode   uint8
			elapsed time.Duration
			err     error
		}
		results := make([]floodResult, floodCount)

		floodCtx, floodCancel := context.WithTimeout(ctx, 3000*time.Millisecond)
		var floodWG sync.WaitGroup
		var fastDone atomic.Int32
		for i := range floodCount {
			floodWG.Add(1)
			go func(idx int) {
				defer floodWG.Done()
				start := time.Now()
				_, rcode, qErr := dns.QueryA(floodCtx, centralAddr, "flood"+strconv.Itoa(idx)+".example.")
				elapsed := time.Since(start)
				results[idx] = floodResult{rcode: rcode, elapsed: elapsed, err: qErr}
				if qErr == nil && rcode == dns.RcodeServFail && elapsed < 500*time.Millisecond {
					fastDone.Add(1)
				}
			}(i)
		}
		t.Cleanup(func() {
			floodCancel()
			floodWG.Wait()
		})

		waitDeadline := time.Now().Add(600 * time.Millisecond)
		for fastDone.Load() < 12 && time.Now().Before(waitDeadline) {
			time.Sleep(5 * time.Millisecond)
		}

		for i := range delegatedProbeCnt {
			start := time.Now()
			qCtx, qCancel := context.WithTimeout(ctx, 600*time.Millisecond)
			ips, rcode, qErr := dns.QueryA(qCtx, centralAddr, "host.healthy.user.i.retrocomp.network.")
			qCancel()
			elapsed := time.Since(start)
			if qErr != nil || rcode != dns.RcodeNoError || !slices.Equal(ips, []uint32{healthyIP}) {
				t.Fatalf("delegated query %d during upstream saturation = (%v, %d, %v) in %v, want ([%s], NOERROR, nil)",
					i, ips, rcode, qErr, elapsed, keytable.FormatIPv4(healthyIP))
			}
			if elapsed > 500*time.Millisecond {
				t.Errorf("delegated query %d took %v during upstream saturation, want <= 500ms", i, elapsed)
			}
		}

		floodWG.Wait()

		var slowServFail int
		for i, res := range results {
			if res.err != nil {
				t.Errorf("upstream flood query %d error: %v", i, res.err)
				continue
			}
			if res.rcode != dns.RcodeServFail {
				t.Errorf("upstream flood query %d rcode = %d, want SERVFAIL (%d)", i, res.rcode, dns.RcodeServFail)
				continue
			}
			if res.elapsed >= 500*time.Millisecond {
				slowServFail++
			}
		}

		st := centralSrv.Stats()
		if slowServFail < 1 || slowServFail > maxUpstreamActive {
			t.Errorf("slow upstream SERVFAIL count = %d, want in [1, %d] (maxConcurrentUpstreamForwards)", slowServFail, maxUpstreamActive)
		}
		if st.DelegatedForwards < delegatedProbeCnt {
			t.Errorf("Stats().DelegatedForwards = %d, want >= %d", st.DelegatedForwards, delegatedProbeCnt)
		}
	})
}

func TestUnspecifiedLoopbackAndHostnameAliasesShareCapWithoutStarvingHealthy(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	const (
		maxPerTargetActive = 8
		forwardTimeout     = 1200 * time.Millisecond
		fastThreshold      = 500 * time.Millisecond
		healthyProbeCount  = 8 // Stay within healthy target's own per-target cap (8).
	)

	answerIP := keytable.IPv4(10, 128, 0, 79)
	healthyIP := keytable.IPv4(10, 128, 0, 91)
	healthyAddr := startCustomUDPResponder(t, func(reqPkt []byte) []byte {
		req, parseErr := dns.ParseMessage(reqPkt)
		if parseErr != nil || len(req.Questions) != 1 {
			return nil
		}
		wire, encErr := dns.EncodeMessage(&dns.Message{
			Header: dns.Header{
				ID:               req.Header.ID,
				Response:         true,
				Authoritative:    true,
				RecursionDesired: req.Header.RecursionDesired,
				Rcode:            dns.RcodeNoError,
			},
			Questions: req.Questions,
			Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, healthyIP)},
		})
		if encErr != nil {
			return nil
		}
		return wire
	})

	runAliasScenario := func(
		t *testing.T,
		aliasAddrs []string,
		localhostIdx int,
		queriesPerAlias int,
		resp *gatedUDPResponder,
	) {
		t.Helper()

		centralZone := dns.NewCentralRCNZone()
		aliasZones := make([]string, len(aliasAddrs))
		for i, addr := range aliasAddrs {
			zone := "loopalias" + strconv.Itoa(i) + ".user.i.retrocomp.network."
			aliasZones[i] = zone
			centralZone.SetDelegation(dns.Delegation{
				Zone:           zone,
				NameserverAddr: addr,
			})
		}
		centralZone.SetDelegation(dns.Delegation{
			Zone:           "healthy.user.i.retrocomp.network.",
			NameserverAddr: healthyAddr,
		})

		srv := dns.NewServer(dns.Config{
			Zone:           centralZone,
			ForwardTimeout: forwardTimeout,
		})

		// Phase 1: verify all spellings actually dial and reach the same responder.
		for i, zone := range aliasZones {
			qWire, err := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: uint16(0x7800 + i), RecursionDesired: true},
				Questions: []dns.Question{{Name: "host." + zone, Type: dns.TypeA, Class: dns.ClassIN}},
			})
			if err != nil {
				t.Fatalf("EncodeMessage(probe %d) error: %v", i, err)
			}
			respWire, err := srv.HandleQuery(qWire)
			if err != nil {
				t.Fatalf("HandleQuery(probe %s -> %s) error: %v", zone, aliasAddrs[i], err)
			}
			resp, err := dns.ParseMessage(respWire)
			if err != nil {
				t.Fatalf("ParseMessage(probe %d) error: %v", i, err)
			}
			if resp.Header.Rcode != dns.RcodeNoError || len(resp.Answers) != 1 || binary.BigEndian.Uint32(resp.Answers[0].RData) != answerIP {
				t.Fatalf("probe %s -> %s returned %+v, want NOERROR with %s", zone, aliasAddrs[i], resp, keytable.FormatIPv4(answerIP))
			}
		}

		// Phase 2: silence the aliased responder and flood all spellings concurrently
		// (> 24 delegatedSem slots). All spellings must share a single 8-slot
		// per-target cap and never starve the healthy delegation.
		resp.silent.Store(true)
		resp.silentHits.Store(0)

		totalQueries := len(aliasZones) * queriesPerAlias
		type floodResult struct {
			rcode   uint8
			elapsed time.Duration
			err     error
		}
		results := make([]floodResult, totalQueries)

		startGate := make(chan struct{})
		var readyWG sync.WaitGroup
		var doneWG sync.WaitGroup
		var fastDone atomic.Int32

		for i := range totalQueries {
			zone := aliasZones[i%len(aliasZones)]
			qWire, err := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: uint16(0x7900 + i), RecursionDesired: true},
				Questions: []dns.Question{{Name: "host." + zone, Type: dns.TypeA, Class: dns.ClassIN}},
			})
			if err != nil {
				t.Fatalf("EncodeMessage(flood %d) error: %v", i, err)
			}
			readyWG.Add(1)
			doneWG.Add(1)
			go func(idx int, pkt []byte) {
				defer doneWG.Done()
				readyWG.Done()
				<-startGate
				start := time.Now()
				respWire, handleErr := srv.HandleQuery(pkt)
				elapsed := time.Since(start)
				if handleErr != nil {
					results[idx] = floodResult{elapsed: elapsed, err: handleErr}
					return
				}
				resp, parseErr := dns.ParseMessage(respWire)
				if parseErr != nil {
					results[idx] = floodResult{elapsed: elapsed, err: parseErr}
					return
				}
				results[idx] = floodResult{rcode: resp.Header.Rcode, elapsed: elapsed}
				if resp.Header.Rcode == dns.RcodeServFail && elapsed < fastThreshold {
					fastDone.Add(1)
				}
			}(i, qWire)
		}

		readyWG.Wait()
		close(startGate)

		// Wait until excess aliased queries are fast-failing while the 8 active slots
		// remain blocked on the silent target.
		waitDeadline := time.Now().Add(600 * time.Millisecond)
		for fastDone.Load() < 16 && time.Now().Before(waitDeadline) && ctx.Err() == nil {
			time.Sleep(5 * time.Millisecond)
		}

		// While the aliased target is saturated across all spellings, a second
		// healthy delegation must resolve quickly with zero failures.
		type healthyResult struct {
			rcode   uint8
			ip      uint32
			elapsed time.Duration
			err     error
		}
		healthyResults := make([]healthyResult, healthyProbeCount)
		var healthyWG sync.WaitGroup
		for i := range healthyProbeCount {
			qWire, err := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: uint16(0x7a00 + i), RecursionDesired: true},
				Questions: []dns.Question{{Name: "host.healthy.user.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
			})
			if err != nil {
				t.Fatalf("EncodeMessage(healthy %d) error: %v", i, err)
			}
			healthyWG.Add(1)
			go func(idx int, pkt []byte) {
				defer healthyWG.Done()
				start := time.Now()
				respWire, handleErr := srv.HandleQuery(pkt)
				elapsed := time.Since(start)
				if handleErr != nil {
					healthyResults[idx] = healthyResult{elapsed: elapsed, err: handleErr}
					return
				}
				resp, parseErr := dns.ParseMessage(respWire)
				if parseErr != nil {
					healthyResults[idx] = healthyResult{elapsed: elapsed, err: parseErr}
					return
				}
				var gotIP uint32
				if len(resp.Answers) == 1 && len(resp.Answers[0].RData) == 4 {
					gotIP = binary.BigEndian.Uint32(resp.Answers[0].RData)
				}
				healthyResults[idx] = healthyResult{rcode: resp.Header.Rcode, ip: gotIP, elapsed: elapsed}
			}(i, qWire)
		}
		healthyWG.Wait()

		for i, res := range healthyResults {
			if res.err != nil || res.rcode != dns.RcodeNoError || res.ip != healthyIP {
				t.Errorf("healthy delegation probe %d during alias flood (%v) = (rcode=%d, ip=%s, err=%v) in %v, want (NOERROR, %s, nil)",
					i, aliasAddrs, res.rcode, keytable.FormatIPv4(res.ip), res.err, res.elapsed, keytable.FormatIPv4(healthyIP))
			}
			if res.elapsed > 500*time.Millisecond {
				t.Errorf("healthy delegation probe %d took %v during alias flood (%v), want <= 500ms", i, res.elapsed, aliasAddrs)
			}
		}

		doneWG.Wait()

		var fastServFail, slowServFail int
		for i, res := range results {
			if res.err != nil {
				t.Errorf("flood query %d error: %v", i, res.err)
				continue
			}
			if res.rcode != dns.RcodeServFail {
				t.Errorf("flood query %d rcode = %d, want SERVFAIL (%d)", i, res.rcode, dns.RcodeServFail)
				continue
			}
			if res.elapsed < fastThreshold {
				fastServFail++
			} else {
				slowServFail++
			}
		}

		hits := resp.silentHits.Load()
		if hits < 1 || hits > maxPerTargetActive {
			t.Errorf("silent responder received %d packets across aliases (%v), want in [1, %d]",
				hits, aliasAddrs, maxPerTargetActive)
		}
		if slowServFail < 1 || slowServFail > maxPerTargetActive {
			t.Errorf("slow SERVFAIL (>= %v) count = %d, want in [1, %d] (shared per-target cap)",
				fastThreshold, slowServFail, maxPerTargetActive)
		}
		wantMinFast := totalQueries - maxPerTargetActive
		if fastServFail < wantMinFast {
			t.Errorf("fast SERVFAIL (< %v) count = %d (slow=%d, hits=%d), want >= %d",
				fastThreshold, fastServFail, slowServFail, hits, wantMinFast)
		}

		// Phase 3: when a localhost alias is present, force all 8 slots to be
		// acquired via "localhost:<port>" and dual-tracked post-dial under its
		// resolved literal IP, then verify every slot is cleanly released.
		if localhostIdx >= 0 {
			var dualTrackWG sync.WaitGroup
			for i := range maxPerTargetActive {
				qWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: uint16(0x7b00 + i), RecursionDesired: true},
					Questions: []dns.Question{{Name: "host." + aliasZones[localhostIdx], Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage(dualTrack %d) error: %v", i, err)
				}
				dualTrackWG.Add(1)
				go func(pkt []byte) {
					defer dualTrackWG.Done()
					_, _ = srv.HandleQuery(pkt)
				}(qWire)
			}
			dualTrackWG.Wait()
		}

		resp.silent.Store(false)
		if localhostIdx >= 0 {
			for _, idx := range []int{0, localhostIdx} {
				qWire, err := dns.EncodeMessage(&dns.Message{
					Header:    dns.Header{ID: uint16(0x7c00 + idx), RecursionDesired: true},
					Questions: []dns.Question{{Name: "host." + aliasZones[idx], Type: dns.TypeA, Class: dns.ClassIN}},
				})
				if err != nil {
					t.Fatalf("EncodeMessage(recovery %d) error: %v", idx, err)
				}
				respWire, err := srv.HandleQuery(qWire)
				if err != nil {
					t.Fatalf("HandleQuery(recovery %s) error: %v", aliasAddrs[idx], err)
				}
				parsedResp, err := dns.ParseMessage(respWire)
				if err != nil {
					t.Fatalf("ParseMessage(recovery %d) error: %v", idx, err)
				}
				if parsedResp.Header.Rcode != dns.RcodeNoError || len(parsedResp.Answers) != 1 || binary.BigEndian.Uint32(parsedResp.Answers[0].RData) != answerIP {
					t.Fatalf("post-release recovery %s returned %+v, want NOERROR with %s (possible slot leak)",
						aliasAddrs[idx], parsedResp, keytable.FormatIPv4(answerIP))
				}
			}
		}

		// Verify all 8 concurrent slots can be acquired simultaneously and succeed
		// after releasing the flood (and dual-track timeout when localhost is
		// present), catching even a 1-slot leak on preKey or resolvedKey.
		resp.setHold()
		type recoveryResult struct {
			rcode uint8
			ip    uint32
			err   error
		}
		concurrentResults := make([]recoveryResult, maxPerTargetActive)
		var concurrentWG sync.WaitGroup
		for i := range maxPerTargetActive {
			zoneIdx := i % len(aliasZones)
			if localhostIdx >= 0 {
				zoneIdx = localhostIdx
			}
			qWire, err := dns.EncodeMessage(&dns.Message{
				Header:    dns.Header{ID: uint16(0x7d00 + i), RecursionDesired: true},
				Questions: []dns.Question{{Name: "host." + aliasZones[zoneIdx], Type: dns.TypeA, Class: dns.ClassIN}},
			})
			if err != nil {
				resp.releaseAll()
				t.Fatalf("EncodeMessage(concurrent recovery %d) error: %v", i, err)
			}
			concurrentWG.Add(1)
			go func(idx int, pkt []byte) {
				defer concurrentWG.Done()
				respWire, handleErr := srv.HandleQuery(pkt)
				if handleErr != nil {
					concurrentResults[idx] = recoveryResult{err: handleErr}
					return
				}
				parsedResp, parseErr := dns.ParseMessage(respWire)
				if parseErr != nil {
					concurrentResults[idx] = recoveryResult{err: parseErr}
					return
				}
				var gotIP uint32
				if len(parsedResp.Answers) == 1 && len(parsedResp.Answers[0].RData) == 4 {
					gotIP = binary.BigEndian.Uint32(parsedResp.Answers[0].RData)
				}
				concurrentResults[idx] = recoveryResult{rcode: parsedResp.Header.Rcode, ip: gotIP}
			}(i, qWire)
		}
		holdDeadline := time.Now().Add(forwardTimeout)
		for resp.heldHits.Load() < maxPerTargetActive && time.Now().Before(holdDeadline) {
			time.Sleep(2 * time.Millisecond)
		}
		gotHeld := resp.heldHits.Load()
		resp.releaseAll()
		concurrentWG.Wait()
		if gotHeld != maxPerTargetActive {
			t.Fatalf("post-release concurrent recovery heldHits = %d, want %d (possible slot leak)", gotHeld, maxPerTargetActive)
		}
		for i, res := range concurrentResults {
			if res.err != nil || res.rcode != dns.RcodeNoError || res.ip != answerIP {
				t.Fatalf("post-release concurrent recovery %d = (%+v), want NOERROR with %s (possible slot leak)",
					i, res, keytable.FormatIPv4(answerIP))
			}
		}
	}

	ipv4Resp, ok := startGatedUDPResponder(t, "udp4", "127.0.0.1:0", answerIP)
	if !ok {
		t.Fatal("failed to listen on udp4 127.0.0.1:0")
	}

	// Probe which address family "localhost" actually dials first in this
	// environment rather than assuming IPv4 precedence.
	localhostNetwork, localhostBind, localhostHost, localhostDialable := probeLocalhostDialFamily()
	localhostResolvesIPv4 := localhostDialable && localhostNetwork == "udp4" && localhostHost == "127.0.0.1"

	ipv4Aliases := []string{
		"127.0.0.1:" + ipv4Resp.port,
		"0.0.0.0:" + ipv4Resp.port,
		":" + ipv4Resp.port,
	}
	ipv4LocalhostIdx := -1
	if localhostResolvesIPv4 {
		ipv4LocalhostIdx = len(ipv4Aliases)
		ipv4Aliases = append(ipv4Aliases, "localhost:"+ipv4Resp.port)
	}
	runAliasScenario(t, ipv4Aliases, ipv4LocalhostIdx, 12, ipv4Resp)

	// When "localhost" resolves to a non-IPv4 address first (e.g., ::1), bind a
	// separate responder on the exact network/address family that Dial("udp",
	// "localhost:...") selects, and test localhost:<port> + its resolved literal
	// IP (e.g., [::1]:<port>).
	if !localhostResolvesIPv4 && localhostDialable {
		hostResp, hostOK := startGatedUDPResponder(t, localhostNetwork, localhostBind, answerIP)
		if !hostOK {
			t.Fatalf("failed to listen on %s %s", localhostNetwork, localhostBind)
		}
		resolvedLiteral := dns.CanonicalForwardTarget(net.JoinHostPort(localhostHost, hostResp.port))
		runAliasScenario(t, []string{resolvedLiteral, "localhost:" + hostResp.port}, 1, 16, hostResp)
	}
}

type gatedUDPResponder struct {
	port       string
	addr       string
	mu         sync.Mutex
	release    chan struct{}
	heldHits   atomic.Int32
	silent     atomic.Bool
	silentHits atomic.Int32
}

func (g *gatedUDPResponder) setHold() {
	g.mu.Lock()
	g.release = make(chan struct{})
	g.heldHits.Store(0)
	g.mu.Unlock()
}

func (g *gatedUDPResponder) releaseAll() {
	g.mu.Lock()
	ch := g.release
	g.release = nil
	g.mu.Unlock()
	if ch != nil {
		close(ch)
	}
}

func startGatedUDPResponder(t *testing.T, network, bindAddr string, answerIP uint32) (*gatedUDPResponder, bool) {
	t.Helper()

	pc, err := net.ListenPacket(network, bindAddr)
	if err != nil {
		return nil, false
	}

	_, port, splitErr := net.SplitHostPort(pc.LocalAddr().String())
	if splitErr != nil {
		_ = pc.Close()
		t.Fatalf("net.SplitHostPort(%q) error: %v", pc.LocalAddr().String(), splitErr)
	}

	g := &gatedUDPResponder{
		port: port,
		addr: pc.LocalAddr().String(),
	}

	reply := func(pkt []byte, remote net.Addr) {
		req, parseErr := dns.ParseMessage(pkt)
		if parseErr != nil || len(req.Questions) != 1 {
			return
		}
		wire, encErr := dns.EncodeMessage(&dns.Message{
			Header: dns.Header{
				ID:               req.Header.ID,
				Response:         true,
				Authoritative:    true,
				RecursionDesired: req.Header.RecursionDesired,
				Rcode:            dns.RcodeNoError,
			},
			Questions: req.Questions,
			Answers:   []dns.Record{dns.ARecord(req.Questions[0].Name, 60, answerIP)},
		})
		if encErr != nil {
			return
		}
		_, _ = pc.WriteTo(wire, remote)
	}

	done := make(chan struct{})
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		buf := make([]byte, 4096)
		for {
			_ = pc.SetReadDeadline(time.Now().Add(50 * time.Millisecond))
			n, remote, readErr := pc.ReadFrom(buf)
			if readErr != nil {
				select {
				case <-done:
					return
				default:
				}
				if errors.Is(readErr, net.ErrClosed) {
					return
				}
				var netErr net.Error
				if errors.As(readErr, &netErr) && netErr.Timeout() {
					continue
				}
				return
			}
			if g.silent.Load() {
				g.silentHits.Add(1)
				continue
			}
			pkt := slices.Clone(buf[:n])
			g.mu.Lock()
			ch := g.release
			g.mu.Unlock()
			if ch != nil {
				g.heldHits.Add(1)
				wg.Add(1)
				go func(reqPkt []byte, addr net.Addr, gate chan struct{}) {
					defer wg.Done()
					select {
					case <-gate:
						reply(reqPkt, addr)
					case <-done:
					}
				}(pkt, remote, ch)
				continue
			}
			reply(pkt, remote)
		}
	}()

	t.Cleanup(func() {
		g.releaseAll()
		close(done)
		if closeErr := pc.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("gated responder Close() error: %v", closeErr)
		}
		wg.Wait()
	})

	return g, true
}

func TestHostnameForwardTracksBothPreAndResolvedKeys(t *testing.T) {
	t.Parallel()

	const (
		maxPerTargetActive = 8
		forwardTimeout     = 2 * time.Second
		fastThreshold      = 750 * time.Millisecond
	)

	answerIP := keytable.IPv4(10, 128, 0, 83)
	filler1IP := keytable.IPv4(10, 128, 0, 84)
	filler2IP := keytable.IPv4(10, 128, 0, 85)
	probeIP := keytable.IPv4(10, 128, 0, 86)

	// Determine the exact IP that net.Dial("udp", "localhost:...") dials so the
	// responder binds the matching address family regardless of IPv4/IPv6 order.
	hostNetwork, hostBind, _, ok := probeLocalhostDialFamily()
	if !ok {
		t.Skip("localhost UDP resolution unavailable in this environment")
	}

	hostResp, ok := startGatedUDPResponder(t, hostNetwork, hostBind, answerIP)
	if !ok {
		t.Fatalf("failed to start gated responder on %s %s", hostNetwork, hostBind)
	}
	hostnameAddr := "localhost:" + hostResp.port
	literalAddr := dns.CanonicalForwardTarget(hostResp.addr)
	if dns.CanonicalForwardTarget(hostnameAddr) == literalAddr {
		t.Fatalf("expected hostname preKey %q to differ from resolved literal key %q",
			dns.CanonicalForwardTarget(hostnameAddr), literalAddr)
	}

	filler1Resp, ok := startGatedUDPResponder(t, "udp4", "127.0.0.1:0", filler1IP)
	if !ok {
		t.Fatal("failed to start filler1 gated responder")
	}
	filler2Resp, ok := startGatedUDPResponder(t, "udp4", "127.0.0.1:0", filler2IP)
	if !ok {
		t.Fatal("failed to start filler2 gated responder")
	}
	probeResp, ok := startGatedUDPResponder(t, "udp4", "127.0.0.1:0", probeIP)
	if !ok {
		t.Fatal("failed to start probe responder")
	}

	centralZone := dns.NewCentralRCNZone()
	const (
		hostZone    = "hostkey.user.i.retrocomp.network."
		literalZone = "literalkey.user.i.retrocomp.network."
		filler1Zone = "filler1.user.i.retrocomp.network."
		filler2Zone = "filler2.user.i.retrocomp.network."
		probeZone   = "probe.user.i.retrocomp.network."
	)
	centralZone.SetDelegation(dns.Delegation{Zone: hostZone, NameserverAddr: hostnameAddr})
	centralZone.SetDelegation(dns.Delegation{Zone: literalZone, NameserverAddr: literalAddr})
	centralZone.SetDelegation(dns.Delegation{Zone: filler1Zone, NameserverAddr: filler1Resp.addr})
	centralZone.SetDelegation(dns.Delegation{Zone: filler2Zone, NameserverAddr: filler2Resp.addr})
	centralZone.SetDelegation(dns.Delegation{Zone: probeZone, NameserverAddr: probeResp.addr})

	srv := dns.NewServer(dns.Config{
		Zone:           centralZone,
		ForwardTimeout: forwardTimeout,
	})

	queryZone := func(id uint16, zone string) (uint8, uint32, time.Duration, error) {
		qWire, encErr := dns.EncodeMessage(&dns.Message{
			Header:    dns.Header{ID: id, RecursionDesired: true},
			Questions: []dns.Question{{Name: "host." + zone, Type: dns.TypeA, Class: dns.ClassIN}},
		})
		if encErr != nil {
			return 0, 0, 0, encErr
		}
		start := time.Now()
		respWire, handleErr := srv.HandleQuery(qWire)
		elapsed := time.Since(start)
		if handleErr != nil {
			return 0, 0, elapsed, handleErr
		}
		resp, parseErr := dns.ParseMessage(respWire)
		if parseErr != nil {
			return 0, 0, elapsed, parseErr
		}
		var gotIP uint32
		if len(resp.Answers) == 1 && len(resp.Answers[0].RData) == 4 {
			gotIP = binary.BigEndian.Uint32(resp.Answers[0].RData)
		}
		return resp.Header.Rcode, gotIP, elapsed, nil
	}

	waitForHits := func(name string, resp *gatedUDPResponder, want int32) {
		t.Helper()
		deadline := time.Now().Add(1500 * time.Millisecond)
		for resp.heldHits.Load() < want && time.Now().Before(deadline) {
			time.Sleep(2 * time.Millisecond)
		}
		if got := resp.heldHits.Load(); got != want {
			t.Fatalf("%s heldHits = %d, want %d", name, got, want)
		}
	}

	// Step 1: hold 8 forwards on localhost:<port> (preKey + resolvedKey both at 8),
	// plus 8 on filler1 and 7 on filler2 = 23 of 24 delegatedSem slots in use,
	// leaving exactly 1 delegatedSem slot free.
	hostResp.setHold()
	filler1Resp.setHold()
	filler2Resp.setHold()

	type queryOutcome struct {
		rcode uint8
		ip    uint32
		err   error
	}
	hostOutcomes := make([]queryOutcome, maxPerTargetActive)
	filler1Outcomes := make([]queryOutcome, maxPerTargetActive)
	filler2Outcomes := make([]queryOutcome, maxPerTargetActive-1)

	var inFlightWG sync.WaitGroup
	for i := range maxPerTargetActive {
		inFlightWG.Add(1)
		go func(idx int) {
			defer inFlightWG.Done()
			rcode, ip, _, err := queryZone(uint16(0x8100+idx), hostZone)
			hostOutcomes[idx] = queryOutcome{rcode: rcode, ip: ip, err: err}
		}(i)
	}
	for i := range maxPerTargetActive {
		inFlightWG.Add(1)
		go func(idx int) {
			defer inFlightWG.Done()
			rcode, ip, _, err := queryZone(uint16(0x8200+idx), filler1Zone)
			filler1Outcomes[idx] = queryOutcome{rcode: rcode, ip: ip, err: err}
		}(i)
	}
	for i := range maxPerTargetActive - 1 {
		inFlightWG.Add(1)
		go func(idx int) {
			defer inFlightWG.Done()
			rcode, ip, _, err := queryZone(uint16(0x8300+idx), filler2Zone)
			filler2Outcomes[idx] = queryOutcome{rcode: rcode, ip: ip, err: err}
		}(i)
	}

	waitForHits("hostResp", hostResp, maxPerTargetActive)
	waitForHits("filler1Resp", filler1Resp, maxPerTargetActive)
	waitForHits("filler2Resp", filler2Resp, maxPerTargetActive-1)

	// Step 2: a 9th query to localhost:<port> must fail fast at
	// acquireDelegatedForwardSlot without dialing or reaching the responder.
	rcode9, _, elapsed9, err9 := queryZone(0x8400, hostZone)
	if err9 != nil || rcode9 != dns.RcodeServFail || elapsed9 >= fastThreshold {
		t.Fatalf("9th hostname query = (rcode=%d, elapsed=%v, err=%v), want fast SERVFAIL (< %v)",
			rcode9, elapsed9, err9, fastThreshold)
	}
	if got := hostResp.heldHits.Load(); got != maxPerTargetActive {
		t.Fatalf("hostResp heldHits after 9th hostname query = %d, want %d", got, maxPerTargetActive)
	}

	// Hammer localhost:<port> concurrently while probing probeZone, which needs
	// the single remaining delegatedSem slot (24th of 24). Because excess
	// localhost:<port> queries are rejected at acquireDelegatedForwardSlot on
	// preKey BEFORE touching delegatedSem or dialing, probeZone must suffer zero
	// contention/failures.
	stopHammer := make(chan struct{})
	var hammerReadyWG sync.WaitGroup
	var hammerWG sync.WaitGroup
	var hammerRejects atomic.Int32
	var hammerBad atomic.Int32
	const hammerWorkers = 4
	for w := range hammerWorkers {
		hammerReadyWG.Add(1)
		hammerWG.Add(1)
		go func(worker int) {
			defer hammerWG.Done()
			hammerReadyWG.Done()
			for iter := 0; ; iter++ {
				select {
				case <-stopHammer:
					return
				default:
				}
				rc, _, dur, qErr := queryZone(uint16(0x8500+worker*32+(iter%32)), hostZone)
				if qErr != nil || rc != dns.RcodeServFail || dur >= fastThreshold {
					hammerBad.Add(1)
					return
				}
				hammerRejects.Add(1)
				runtime.Gosched()
			}
		}(w)
	}
	hammerReadyWG.Wait()
	hammerWaitDeadline := time.Now().Add(500 * time.Millisecond)
	for hammerRejects.Load() < hammerWorkers && time.Now().Before(hammerWaitDeadline) {
		time.Sleep(time.Millisecond)
	}

	for i := range 32 {
		rc, gotIP, dur, qErr := queryZone(uint16(0x8800+i), probeZone)
		if qErr != nil || rc != dns.RcodeNoError || gotIP != probeIP {
			close(stopHammer)
			hammerWG.Wait()
			t.Fatalf("probeZone query %d during hostname hammer = (rcode=%d, ip=%s, dur=%v, err=%v), want (NOERROR, %s, nil) — hostname rejections consumed delegatedSem",
				i, rc, keytable.FormatIPv4(gotIP), dur, qErr, keytable.FormatIPv4(probeIP))
		}
	}
	close(stopHammer)
	hammerWG.Wait()
	if bad := hammerBad.Load(); bad != 0 {
		t.Fatalf("hostname hammer had %d non-fast-SERVFAIL responses, want 0", bad)
	}
	if got := hostResp.heldHits.Load(); got != maxPerTargetActive {
		t.Fatalf("hostResp heldHits after hostname hammer = %d, want %d", got, maxPerTargetActive)
	}

	// Step 3: queries to the literal resolved IP must ALSO be capped at the
	// shared 8-slot limit while the 8 hostname forwards are in flight.
	for i := range 4 {
		rc, _, dur, qErr := queryZone(uint16(0x8900+i), literalZone)
		if qErr != nil || rc != dns.RcodeServFail || dur >= fastThreshold {
			t.Fatalf("literal IP query %d while hostname saturated = (rcode=%d, elapsed=%v, err=%v), want fast SERVFAIL (< %v)",
				i, rc, dur, qErr, fastThreshold)
		}
	}
	if got := hostResp.heldHits.Load(); got != maxPerTargetActive {
		t.Fatalf("hostResp heldHits after literal IP probes = %d, want %d", got, maxPerTargetActive)
	}

	// Step 4: release all 23 held forwards and verify they succeed cleanly.
	hostResp.releaseAll()
	filler1Resp.releaseAll()
	filler2Resp.releaseAll()
	inFlightWG.Wait()

	for i, res := range hostOutcomes {
		if res.err != nil || res.rcode != dns.RcodeNoError || res.ip != answerIP {
			t.Fatalf("initial hostZone query %d = (%+v), want NOERROR with %s", i, res, keytable.FormatIPv4(answerIP))
		}
	}
	for i, res := range filler1Outcomes {
		if res.err != nil || res.rcode != dns.RcodeNoError || res.ip != filler1IP {
			t.Fatalf("filler1 query %d = (%+v), want NOERROR with %s", i, res, keytable.FormatIPv4(filler1IP))
		}
	}
	for i, res := range filler2Outcomes {
		if res.err != nil || res.rcode != dns.RcodeNoError || res.ip != filler2IP {
			t.Fatalf("filler2 query %d = (%+v), want NOERROR with %s", i, res, keytable.FormatIPv4(filler2IP))
		}
	}

	// Step 5: verify both preKey and resolvedKey were completely cleared (all 8
	// concurrent slots available again on both hostname and literal IP), and that
	// a post-dial rejection on trackResolvedDelegatedTarget does not decrement
	// resolvedKey or leak preKey.
	hostResp.setHold()
	var hostRecoveryWG sync.WaitGroup
	hostRecovery := make([]queryOutcome, maxPerTargetActive)
	for i := range maxPerTargetActive {
		hostRecoveryWG.Add(1)
		go func(idx int) {
			defer hostRecoveryWG.Done()
			rc, ip, _, err := queryZone(uint16(0x8a00+idx), hostZone)
			hostRecovery[idx] = queryOutcome{rcode: rc, ip: ip, err: err}
		}(i)
	}
	waitForHits("hostResp recovery (hostname)", hostResp, maxPerTargetActive)
	hostResp.releaseAll()
	hostRecoveryWG.Wait()
	for i, res := range hostRecovery {
		if res.err != nil || res.rcode != dns.RcodeNoError || res.ip != answerIP {
			t.Fatalf("post-release hostZone recovery %d = (%+v), want NOERROR with %s", i, res, keytable.FormatIPv4(answerIP))
		}
	}

	hostResp.setHold()
	var literalRecoveryWG sync.WaitGroup
	literalRecovery := make([]queryOutcome, maxPerTargetActive)
	for i := range maxPerTargetActive {
		literalRecoveryWG.Add(1)
		go func(idx int) {
			defer literalRecoveryWG.Done()
			rc, ip, _, err := queryZone(uint16(0x8b00+idx), literalZone)
			literalRecovery[idx] = queryOutcome{rcode: rc, ip: ip, err: err}
		}(i)
	}
	waitForHits("hostResp recovery (literal)", hostResp, maxPerTargetActive)

	// While 8 literal IP forwards are in flight, trigger 8 post-dial rejections
	// on hostZone. Each must fail fast at trackResolvedDelegatedTarget without
	// decrementing resolvedKey or leaking preKey.
	for i := range maxPerTargetActive {
		rcRev, _, durRev, errRev := queryZone(uint16(0x8c00+i), hostZone)
		if errRev != nil || rcRev != dns.RcodeServFail || durRev >= fastThreshold {
			t.Fatalf("hostname query %d while literal IP saturated = (rcode=%d, elapsed=%v, err=%v), want fast SERVFAIL",
				i, rcRev, durRev, errRev)
		}
	}
	rcLit9, _, durLit9, errLit9 := queryZone(0x8c20, literalZone)
	if errLit9 != nil || rcLit9 != dns.RcodeServFail || durLit9 >= fastThreshold {
		t.Fatalf("9th literal IP query after rejected hostname dials = (rcode=%d, elapsed=%v, err=%v), want fast SERVFAIL",
			rcLit9, durLit9, errLit9)
	}
	if got := hostResp.heldHits.Load(); got != maxPerTargetActive {
		t.Fatalf("hostResp heldHits during literal saturation = %d, want %d", got, maxPerTargetActive)
	}

	hostResp.releaseAll()
	literalRecoveryWG.Wait()
	for i, res := range literalRecovery {
		if res.err != nil || res.rcode != dns.RcodeNoError || res.ip != answerIP {
			t.Fatalf("post-release literalZone recovery %d = (%+v), want NOERROR with %s", i, res, keytable.FormatIPv4(answerIP))
		}
	}

	// Verify all 8 concurrent hostZone forwards can be acquired simultaneously
	// and succeed after the 8 post-dial rejections and literal release, catching
	// even a 1-slot preKey or resolvedKey leak.
	hostResp.setHold()
	var finalHostWG sync.WaitGroup
	finalHost := make([]queryOutcome, maxPerTargetActive)
	for i := range maxPerTargetActive {
		finalHostWG.Add(1)
		go func(idx int) {
			defer finalHostWG.Done()
			rc, ip, _, err := queryZone(uint16(0x8d00+idx), hostZone)
			finalHost[idx] = queryOutcome{rcode: rc, ip: ip, err: err}
		}(i)
	}
	waitForHits("hostResp final recovery (hostname)", hostResp, maxPerTargetActive)
	hostResp.releaseAll()
	finalHostWG.Wait()
	for i, res := range finalHost {
		if res.err != nil || res.rcode != dns.RcodeNoError || res.ip != answerIP {
			t.Fatalf("final hostZone concurrent recovery %d = (%+v), want NOERROR with %s", i, res, keytable.FormatIPv4(answerIP))
		}
	}
}

func TestCanonicalForwardTarget(t *testing.T) {
	t.Parallel()

	cases := []struct {
		addr string
		want string
	}{
		// IPv6 loopback and zone ID aliases.
		{addr: "[::1]:5353", want: "[::1]:5353"},
		{addr: "[::1%a]:5353", want: "[::1]:5353"},
		{addr: "[::1%b]:5353", want: "[::1]:5353"},
		{addr: "[::1%c]:5353", want: "[::1]:5353"},
		{addr: "[0:0::1%eth0]:05353", want: "[::1]:5353"},
		{addr: "[fe80::1%eth0]:5353", want: "[fe80::1]:5353"},
		{addr: "[fe80::1%eth1]:5353", want: "[fe80::1]:5353"},

		// IPv6 unspecified (with and without zone) maps to ::1.
		{addr: "[::]:5353", want: "[::1]:5353"},
		{addr: "[::%lo]:5353", want: "[::1]:5353"},

		// IPv4, IPv4 unspecified, empty host, and IPv4-mapped IPv6 (with and without zone).
		{addr: "127.0.0.1:5353", want: "127.0.0.1:5353"},
		{addr: "127.0.0.1:05353", want: "127.0.0.1:5353"},
		{addr: "0.0.0.0:5353", want: "127.0.0.1:5353"},
		{addr: ":5353", want: "127.0.0.1:5353"},
		{addr: "[::ffff:127.0.0.1]:5353", want: "127.0.0.1:5353"},
		{addr: "[::ffff:127.0.0.1%a]:5353", want: "127.0.0.1:5353"},
		{addr: "[::ffff:127.0.0.1%eth0]:05353", want: "127.0.0.1:5353"},
		{addr: "[::ffff:0.0.0.0]:5353", want: "127.0.0.1:5353"},
		{addr: "[::ffff:0.0.0.0%eth0]:5353", want: "127.0.0.1:5353"},

		// Hostname normalization.
		{addr: "LOCALHOST.:5353", want: "localhost:5353"},
		{addr: " LocalHost:05353 ", want: "localhost:5353"},
	}

	for _, tc := range cases {
		if got := dns.CanonicalForwardTarget(tc.addr); got != tc.want {
			t.Errorf("CanonicalForwardTarget(%q) = %q, want %q", tc.addr, got, tc.want)
		}
	}
}
