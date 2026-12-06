GO              ?= go
AFL_CC          ?= afl-clang-fast
AFL_FUZZ        ?= afl-fuzz
SMOKE_SECS      ?= 5

KEYTABLE_DIR    := ../../pkg/keytable
KEYTABLE_SRCS   := $(KEYTABLE_DIR)/crypto.go \
                   $(KEYTABLE_DIR)/keyfile.go \
                   $(KEYTABLE_DIR)/subnets.go \
                   $(KEYTABLE_DIR)/ttl.go \
                   $(KEYTABLE_DIR)/validate.go
BAZEL_PB_DIR    := ../../bazel-bin/librcn-api/go_/retrocomp.network/librcn-api
PROTO_DIR       := ../../librcn-api
PROTO_SRCS      := $(PROTO_DIR)/common.proto $(PROTO_DIR)/coord.proto $(PROTO_DIR)/services.proto

STAGING_DIR     := .staging
STAGING_STAMP   := $(STAGING_DIR)/.stamp

AFL_CFLAGS      := -O2 -Wall -Wextra
AFL_LDFLAGS     := -lpthread -lm -ldl

AFL_ENV         := AFL_SKIP_CPUFREQ=1 \
                   AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1 \
                   AFL_NO_UI=1 \
                   GOTRACEBACK=crash

.PHONY: all corpus smoke run-validate run-verify run-keyfile clean distclean

all: fuzz-validate fuzz-verify fuzz-keyfile

$(STAGING_STAMP): $(KEYTABLE_SRCS) $(PROTO_SRCS)
	@mkdir -p $(STAGING_DIR)/librcn-api $(STAGING_DIR)/keytable
	@printf 'module retrocomp.network/librcn-api\n\ngo 1.27\n\nrequire google.golang.org/protobuf v1.36.12\n' > $(STAGING_DIR)/librcn-api/go.mod
	@if [ -f "$(BAZEL_PB_DIR)/coord.pb.go" ]; then \
		cp "$(BAZEL_PB_DIR)/common.pb.go" "$(BAZEL_PB_DIR)/coord.pb.go" "$(BAZEL_PB_DIR)/services.pb.go" $(STAGING_DIR)/librcn-api/; \
	else \
		echo "bazel-bin pb.go not found; generating via protoc + protoc-gen-go"; \
		PROTOC_GEN_GO="$$(command -v protoc-gen-go || true)"; \
		if [ -z "$$PROTOC_GEN_GO" ]; then \
			PROTOC_GEN_GO="$(CURDIR)/$(STAGING_DIR)/protoc-gen-go"; \
			$(GO) build -o "$$PROTOC_GEN_GO" google.golang.org/protobuf/cmd/protoc-gen-go; \
		fi; \
		protoc -I../.. \
			--plugin=protoc-gen-go="$$PROTOC_GEN_GO" \
			--go_out=$(STAGING_DIR)/librcn-api \
			--go_opt=paths=source_relative \
			librcn-api/common.proto librcn-api/coord.proto librcn-api/services.proto; \
		mv $(STAGING_DIR)/librcn-api/librcn-api/*.pb.go $(STAGING_DIR)/librcn-api/; \
		rmdir $(STAGING_DIR)/librcn-api/librcn-api; \
	fi
	@printf 'module retrocomp.network/pkg/keytable\n\ngo 1.27\n\nrequire (\n\tgoogle.golang.org/protobuf v1.36.12\n\tretrocomp.network/librcn-api v0.0.0\n)\n' > $(STAGING_DIR)/keytable/go.mod
	@cp $(KEYTABLE_SRCS) $(STAGING_DIR)/keytable/
	@touch $@

librcnfuzz.a librcnfuzz.h: $(STAGING_STAMP) go.mod go.sum keys.go harness.go
	CGO_ENABLED=1 $(GO) build -buildmode=c-archive -tags=libfuzzer -gcflags=all=-d=libfuzzer -o librcnfuzz.a .

fuzz-validate: driver.c librcnfuzz.a librcnfuzz.h
	$(AFL_CC) $(AFL_CFLAGS) -DTARGET_VALIDATE driver.c librcnfuzz.a $(AFL_LDFLAGS) -o $@

fuzz-verify: driver.c librcnfuzz.a librcnfuzz.h
	$(AFL_CC) $(AFL_CFLAGS) -DTARGET_VERIFY driver.c librcnfuzz.a $(AFL_LDFLAGS) -o $@

fuzz-keyfile: driver.c librcnfuzz.a librcnfuzz.h
	$(AFL_CC) $(AFL_CFLAGS) -DTARGET_KEYFILE driver.c librcnfuzz.a $(AFL_LDFLAGS) -o $@

corpus: $(STAGING_STAMP) go.mod go.sum keys.go seedgen.go
	$(GO) run -tags=seedgen . corpus

smoke: all corpus
	@rm -rf out/smoke-validate out/smoke-verify out/smoke-keyfile
	@mkdir -p out/smoke-validate out/smoke-verify out/smoke-keyfile
	@echo "=== Replaying corpus seeds (validate) ==="
	./fuzz-validate corpus/validate/*
	@echo "=== Replaying corpus seeds (verify) ==="
	./fuzz-verify corpus/verify/*
	@echo "=== Replaying corpus seeds (keyfile) ==="
	./fuzz-keyfile corpus/keyfile/*
	@echo "=== Running AFL++ smoke test: fuzz-validate ($(SMOKE_SECS)s) ==="
	$(AFL_ENV) $(AFL_FUZZ) -V $(SMOKE_SECS) -i corpus/validate -o out/smoke-validate -- ./fuzz-validate
	@echo "=== Running AFL++ smoke test: fuzz-verify ($(SMOKE_SECS)s) ==="
	$(AFL_ENV) $(AFL_FUZZ) -V $(SMOKE_SECS) -i corpus/verify -o out/smoke-verify -- ./fuzz-verify
	@echo "=== Running AFL++ smoke test: fuzz-keyfile ($(SMOKE_SECS)s) ==="
	$(AFL_ENV) $(AFL_FUZZ) -V $(SMOKE_SECS) -i corpus/keyfile -o out/smoke-keyfile -- ./fuzz-keyfile
	@echo "=== Smoke test summary: validate ==="
	@grep -E '^(execs_done|execs_per_sec|bitmap_cvg|stability|corpus_count|saved_crashes|saved_hangs)' out/smoke-validate/default/fuzzer_stats
	@echo "=== Smoke test summary: verify ==="
	@grep -E '^(execs_done|execs_per_sec|bitmap_cvg|stability|corpus_count|saved_crashes|saved_hangs)' out/smoke-verify/default/fuzzer_stats
	@echo "=== Smoke test summary: keyfile ==="
	@grep -E '^(execs_done|execs_per_sec|bitmap_cvg|stability|corpus_count|saved_crashes|saved_hangs)' out/smoke-keyfile/default/fuzzer_stats
	@awk '/^saved_crashes/{ if ($$3+0 != 0) exit 1 }' out/smoke-validate/default/fuzzer_stats
	@awk '/^saved_crashes/{ if ($$3+0 != 0) exit 1 }' out/smoke-verify/default/fuzzer_stats
	@awk '/^saved_crashes/{ if ($$3+0 != 0) exit 1 }' out/smoke-keyfile/default/fuzzer_stats
	@awk '/^saved_hangs/{ if ($$3+0 != 0) exit 1 }' out/smoke-validate/default/fuzzer_stats
	@awk '/^saved_hangs/{ if ($$3+0 != 0) exit 1 }' out/smoke-verify/default/fuzzer_stats
	@awk '/^saved_hangs/{ if ($$3+0 != 0) exit 1 }' out/smoke-keyfile/default/fuzzer_stats

run-validate: fuzz-validate corpus
	@mkdir -p out/validate
	GOTRACEBACK=crash $(AFL_FUZZ) -i corpus/validate -o out/validate -- ./fuzz-validate

run-verify: fuzz-verify corpus
	@mkdir -p out/verify
	GOTRACEBACK=crash $(AFL_FUZZ) -i corpus/verify -o out/verify -- ./fuzz-verify

run-keyfile: fuzz-keyfile corpus
	@mkdir -p out/keyfile
	GOTRACEBACK=crash $(AFL_FUZZ) -i corpus/keyfile -o out/keyfile -- ./fuzz-keyfile

clean:
	rm -rf fuzz-validate fuzz-verify fuzz-keyfile librcnfuzz.a librcnfuzz.h *.o out $(STAGING_DIR)

distclean: clean
	rm -rf corpus
