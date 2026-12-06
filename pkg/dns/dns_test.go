package dns_test

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"math/rand/v2"
	"net"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync"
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

	// 6. Response packet (QR=1) is dropped with ErrNotAQuery.
	respPkt, err := dns.EncodeMessage(&dns.Message{
		Header:    dns.Header{ID: 0x0040, Response: true},
		Questions: []dns.Question{{Name: "mgmt.svc.i.retrocomp.network.", Type: dns.TypeA, Class: dns.ClassIN}},
	})
	if err != nil {
		t.Fatalf("EncodeMessage(QR=1) error: %v", err)
	}
	if _, err := srv.HandleQuery(respPkt); !errors.Is(err, dns.ErrNotAQuery) {
		t.Errorf("HandleQuery(QR=1) error = %v, want %v", err, dns.ErrNotAQuery)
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

	// 9. TypeANY lookup and SetRecords removal.
	if recs, found := bigZone.Lookup("many.big.i.retrocomp.network.", dns.TypeANY); !found || len(recs) != 20 {
		t.Errorf("Lookup(ANY) = (%d, %v), want (20, true)", len(recs), found)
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
