//go:build ignore

#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "librcnfuzz.h"

#if !defined(TARGET_VALIDATE) && !defined(TARGET_VERIFY) && !defined(TARGET_KEYFILE)
#error "Must define one of TARGET_VALIDATE, TARGET_VERIFY, or TARGET_KEYFILE"
#endif

/*
 * AFL++ shared-memory persistent-mode setup.
 *
 * Go's -buildmode=c-archive initializes the Go runtime and spawns OS threads
 * (sysmon, GC workers) in a default-priority .init_array constructor
 * (_rt0_amd64_linux_lib). Forking after Go spawns threads deadlocks children
 * because POSIX fork() only clones the calling thread.
 *
 * We therefore start the AFL++ forkserver in constructor(101), which runs
 * after AFL++'s __afl_auto_early (priority 3, SHM setup) and BEFORE Go's
 * default-priority runtime constructor. Each forked child initializes Go once
 * and executes 1000 inputs in-process via __AFL_LOOP(1000).
 */
__AFL_FUZZ_INIT();

extern uint8_t *__afl_area_ptr;
extern uint32_t __afl_map_size;
extern void __afl_manual_init(void);

#define MAX_COUNTER_RANGES 16
#define MAX_REPLAY_SIZE (16 * 1024 * 1024)
#define GO_AFL_GUARD_SLOTS 65536U

/*
 * Reserve 65,536 PCGUARD slots in __sancov_guards so AFL++'s PCGUARD runtime
 * allocates a >= 64 KiB coverage bitmap at priority 2 and assigns each Go
 * basic-block counter its own collision-free index in __afl_area_ptr.
 */
__attribute__((section("__sancov_guards"), used))
static uint32_t g_go_coverage_guards[GO_AFL_GUARD_SLOTS];

__attribute__((constructor(101), no_sanitize("coverage")))
static void rcn_start_forkserver_before_go(void) {
    __afl_manual_init();
}

typedef struct {
    uint8_t *start;
    size_t len;
} counter_range_t;

static counter_range_t g_ranges[MAX_COUNTER_RANGES];
static size_t g_num_ranges = 0;

/*
 * Go runtime/libfuzzer.go (enabled via -tags=libfuzzer -gcflags=all=-d=libfuzzer)
 * registers Go's __sancov_cntrs 8-bit basic-block hit counters via these two
 * SanitizerCoverage hooks during Go runtime initialization.
 *
 * Integer and string comparison hooks (__sanitizer_cov_trace_cmp{1,2,4,8},
 * __sanitizer_cov_trace_const_cmp{1,2,4,8}, __sanitizer_weak_hook_strcmp) are
 * already provided directly by AFL++'s afl-compiler-rt.o.
 */
__attribute__((no_sanitize("coverage")))
void __sanitizer_cov_8bit_counters_init(uint8_t *start, uint8_t *stop) {
    if (start == NULL || stop == NULL || stop <= start) {
        return;
    }
    if (g_num_ranges < MAX_COUNTER_RANGES) {
        g_ranges[g_num_ranges].start = start;
        g_ranges[g_num_ranges].len = (size_t)(stop - start);
        g_num_ranges++;
    }
}

__attribute__((no_sanitize("coverage")))
void __sanitizer_cov_pcs_init(const uintptr_t *pcs_beg, const uintptr_t *pcs_end) {
    (void)pcs_beg;
    (void)pcs_end;
}

__attribute__((no_sanitize("coverage")))
static void reset_go_counters(void) {
    for (size_t r = 0; r < g_num_ranges; r++) {
        memset(g_ranges[r].start, 0, g_ranges[r].len);
    }
}

/*
 * Fold Go's 8-bit basic-block counters into AFL++'s shared coverage bitmap
 * (__afl_area_ptr) using our reserved PCGUARD slot table, and clear each
 * non-zero Go counter in a single pass.
 */
__attribute__((no_sanitize("coverage")))
static size_t flush_go_counters_to_afl(void) {
    uint8_t *area = __afl_area_ptr;
    uint32_t map_size = __afl_map_size;
    size_t hits = 0;
    size_t base = 0;

    for (size_t r = 0; r < g_num_ranges; r++) {
        uint8_t *buf = g_ranges[r].start;
        size_t len = g_ranges[r].len;
        size_t i = 0;

        /* Fast path: skip 8 zero counters at a time. */
        for (; i + 8 <= len; i += 8) {
            uint64_t word;
            memcpy(&word, buf + i, sizeof(word));
            if (word == 0) {
                continue;
            }
            for (size_t b = 0; b < 8; b++) {
                uint8_t c = buf[i + b];
                if (c != 0) {
                    buf[i + b] = 0;
                    hits++;
                    if (area != NULL) {
                        uint32_t slot = g_go_coverage_guards[(base + i + b) % GO_AFL_GUARD_SLOTS];
                        if (slot != 0 && slot < map_size) {
                            uint32_t sum = (uint32_t)area[slot] + (uint32_t)c;
                            area[slot] = (sum > 255U) ? 255U : (uint8_t)sum;
                        }
                    }
                }
            }
        }

        for (; i < len; i++) {
            uint8_t c = buf[i];
            if (c != 0) {
                buf[i] = 0;
                hits++;
                if (area != NULL) {
                    uint32_t slot = g_go_coverage_guards[(base + i) % GO_AFL_GUARD_SLOTS];
                    if (slot != 0 && slot < map_size) {
                        uint32_t sum = (uint32_t)area[slot] + (uint32_t)c;
                        area[slot] = (sum > 255U) ? 255U : (uint8_t)sum;
                    }
                }
            }
        }

        base += len;
    }

    return hits;
}

__attribute__((no_sanitize("coverage")))
static size_t total_go_counters(void) {
    size_t total = 0;
    for (size_t r = 0; r < g_num_ranges; r++) {
        total += g_ranges[r].len;
    }
    return total;
}

__attribute__((no_sanitize("coverage")))
static size_t run_one(const uint8_t *buf, size_t len) {
#if defined(TARGET_VALIDATE)
    RCNFuzzValidateKeyTable((uint8_t *)buf, len);
#elif defined(TARGET_VERIFY)
    RCNFuzzVerifySignedKeyTable((uint8_t *)buf, len);
#elif defined(TARGET_KEYFILE)
    RCNFuzzKeyFile((uint8_t *)buf, len);
#endif
    return flush_go_counters_to_afl();
}

#if defined(TARGET_KEYFILE)
static void register_keyfile_cleanup(void) {
    static int registered = 0;
    if (!registered) {
        atexit(RCNFuzzCleanupKeyFile);
        registered = 1;
    }
}
#endif

static int replay_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (fp == NULL) {
        perror(path);
        return 1;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        perror(path);
        fclose(fp);
        return 1;
    }
    long sz = ftell(fp);
    if (sz < 0 || (size_t)sz > MAX_REPLAY_SIZE) {
        fprintf(stderr, "%s: invalid size %ld\n", path, sz);
        fclose(fp);
        return 1;
    }
    rewind(fp);

    uint8_t *data = NULL;
    if (sz > 0) {
        data = (uint8_t *)malloc((size_t)sz);
        if (data == NULL) {
            fprintf(stderr, "%s: out of memory\n", path);
            fclose(fp);
            return 1;
        }
        if (fread(data, 1, (size_t)sz, fp) != (size_t)sz) {
            perror(path);
            free(data);
            fclose(fp);
            return 1;
        }
    }
    fclose(fp);

    RCNFuzzInit();
#if defined(TARGET_KEYFILE)
    RCNFuzzInitKeyFile();
    register_keyfile_cleanup();
#endif
    reset_go_counters();
    size_t hits = run_one(data, (size_t)sz);
    fprintf(stderr, "[replay] %s (%ld bytes, %zu/%zu Go blocks hit, afl_map_size=%u)\n",
            path, sz, hits, total_go_counters(), __afl_map_size);
    free(data);
    return 0;
}

int main(int argc, char **argv) {
    /* Standalone single- or multi-file replay mode for reproducing crashes. */
    if (argc >= 2) {
        int rc = 0;
        for (int i = 1; i < argc; i++) {
            if (replay_file(argv[i]) != 0) {
                rc = 1;
            }
        }
        return rc;
    }

    /* AFL++ persistent shared-memory fuzzing loop. */
    unsigned char *buf = __AFL_FUZZ_TESTCASE_BUF;
    /* Block until Go c-archive runtime & init() warm-up are 100% complete. */
    RCNFuzzInit();
#if defined(TARGET_KEYFILE)
    RCNFuzzInitKeyFile();
    register_keyfile_cleanup();
#endif
    reset_go_counters();

    while (__AFL_LOOP(1000)) {
        int len = __AFL_FUZZ_TESTCASE_LEN;
        if (len < 0) {
            len = 0;
        }
        run_one((const uint8_t *)buf, (size_t)len);
    }

    return 0;
}
