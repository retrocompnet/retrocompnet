# RCN KeyTable AFL++ Coverage-Guided Fuzzing Harness

This directory contains a standalone **AFL++ (`afl-fuzz++5.03c`)** coverage-guided
persistent-mode fuzzing harness for `pkg/keytable` (`ValidateKeyTable`,
`ValidatePeerRecord`, `BuildIndex`, `VerifySignedKeyTable`, `LoadSignerV1`,
`LoadPublicKeyV1`, `SavePublicKeyV1`, `PeriodHealthy`, `StepTTL`, and overlay
subnet disjointness).

## How It Works

1. **Go instrumentation (`librcnfuzz.a`)**:
   Built with `CGO_ENABLED=1 go build -buildmode=c-archive -tags=libfuzzer -gcflags=all=-d=libfuzzer`.
   Go emits 8-bit basic-block coverage counters (`__sancov_cntrs`) plus integer and
   string comparison hooks (`__sanitizer_cov_trace_cmp*`, `__sanitizer_weak_hook_strcmp`)
   for `pkg/keytable`, `librcn-api`, `google.golang.org/protobuf`, and stdlib crypto.
2. **C persistent-mode driver (`driver.c`)**:
   Compiled with `afl-clang-fast` (`LLVM-PCGUARD`) into three binaries:
   - `fuzz-validate` (`-DTARGET_VALIDATE`) -> calls `RCNFuzzValidateKeyTable`
   - `fuzz-verify` (`-DTARGET_VERIFY`) -> calls `RCNFuzzVerifySignedKeyTable`
   - `fuzz-keyfile` (`-DTARGET_KEYFILE`) -> calls `RCNFuzzKeyFile` (fuzzes `LoadSignerV1` and `LoadPublicKeyV1` via an in-memory `memfd` and checks signing/verification & save/load round-trip invariants)
   - Reserves 65,536 PCGUARD slots in `__sancov_guards` so every Go basic block gets
     a collision-free slot in AFL++'s shared coverage bitmap (`__afl_area_ptr`).
   - Starts the AFL++ forkserver in `constructor(101)` **before** Go's default-priority
     c-archive constructor spawns runtime threads, then runs `RCNFuzzInit()` once per
     forked child to finish Go `init()` / protobuf descriptor warm-up before entering
     `__AFL_LOOP(1000)` (achieving 95–100% calibration stability).
   - Converts any Go invariant panic into `SIGABRT` via `recover() -> C.abort()`
     (plus `GOTRACEBACK=crash`) so AFL++ reliably records every failure as a crash.
3. **Deterministic authority key (`keys.go` + `seedgen.go`)**:
   Both the harness and seed generator derive the same deterministic
   `CRYPTO_SUITE_VERSION_V1` hybrid keypair (ECDSA P-384 + ML-DSA-65, key ID
   `rcn-fuzz-authority-v1`) so valid `SignedKeyTable` seeds verify cleanly in
   `fuzz-verify` and exercise post-signature epoch, lease, and `WF_KeyTable` paths.

## Quick Start

```bash
cd fuzz/afl

# Build all three AFL++ instrumented binaries and generate seed corpora
make all corpus

# Run a 5-second AFL++ smoke test on all three targets
make smoke

# Clean binaries, temporary staging, and campaign output (keeps corpus/ seeds)
make clean
```

## Running Full AFL++ Campaigns

Single-core campaigns:

```bash
# KeyTable validation, Index bijection, subnet disjointness, and TTL invariants
AFL_SKIP_CPUFREQ=1 AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1 \
  make run-validate

# SignedKeyTable hybrid ECDSA P-384 + ML-DSA-65 verification & fail-closed checks
AFL_SKIP_CPUFREQ=1 AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1 \
  make run-verify

# Keyfile JSON/PEM/PKCS#8/PKIX/ML-DSA-65 parsing & round-trip invariants
AFL_SKIP_CPUFREQ=1 AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1 \
  make run-keyfile
```

Multi-core parallel campaign example (one main + secondary workers):

```bash
mkdir -p out/validate
GOTRACEBACK=crash afl-fuzz -M main01 -i corpus/validate -o out/validate -- ./fuzz-validate
GOTRACEBACK=crash afl-fuzz -S sec01  -i corpus/validate -o out/validate -- ./fuzz-validate
```

> **Note:** On Linux hosts where `/proc/sys/kernel/core_pattern` pipes to a crash
> handler, either run `echo core | sudo tee /proc/sys/kernel/core_pattern` or set
> `AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1`. Set `AFL_SKIP_CPUFREQ=1` if your CPU
> governor is not `performance`.

## Reproducing Crash Inputs

Passing one or more file paths on the command line runs standalone replay mode
(bypassing the AFL++ forkserver/loop) and prints per-input Go basic-block coverage:

```bash
GOTRACEBACK=crash ./fuzz-validate out/validate/default/crashes/id:000000,...
GOTRACEBACK=crash ./fuzz-verify   out/verify/default/crashes/id:000000,...
GOTRACEBACK=crash ./fuzz-keyfile  out/keyfile/default/crashes/id:000000,...
```

## Running Go Native Fuzzing (`go test -fuzz`)

For quick Go-native fuzz targets in `pkg/keytable` (or via Bazel / `go test`):

```bash
# If running native Go fuzzing directly against a Go module containing Fuzz* tests:
go test -fuzz=FuzzValidateKeyTable -fuzztime=30s ./pkg/keytable
go test -fuzz=FuzzVerifySignedKeyTable -fuzztime=30s ./pkg/keytable
go test -fuzz=FuzzLoadSignerV1 -fuzztime=30s ./pkg/keytable
go test -fuzz=FuzzLoadPublicKeyV1 -fuzztime=30s ./pkg/keytable
```
