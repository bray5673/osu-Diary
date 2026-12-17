#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <psapi.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define OSU_API __declspec(dllexport)
#else
#define OSU_API
#endif

#define OSU_STATUS_PLAY       2
#define OSU_STATUS_RESULTS    7
#define OSU_MAX_ERRORS        20000
#define OSU_MAX_PLAYER_CHARS  104
#define OSU_MAX_TITLE_CHARS   512
#define OSU_SCAN_CHUNK        (2 * 1024 * 1024)
#define OSU_SCAN_OVERLAP      32

#define OSU_POLL_ONLY_PLAY    1u
#define OSU_POLL_WITH_TITLE   2u

#define OSU_MOD_DT            (1u << 6)
#define OSU_MOD_HT            (1u << 8)
#define OSU_MOD_NC            (1u << 9)

typedef struct OsuPattern {
    const uint8_t *bytes;
    const uint8_t *mask;
    size_t         len;
    size_t         anchor_off;
    uint8_t        anchor_byte;
} OsuPattern;


static const uint8_t PAT_RULESETS_B[] = { 0x7D, 0x15, 0xA1, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0 };
static const uint8_t PAT_RULESETS_M[] = { 1, 1, 1, 0, 0, 0, 0, 1, 1 };

static const uint8_t PAT_STATUS_B[]   = { 0x48, 0x83, 0xF8, 0x04, 0x73, 0x1E };
static const uint8_t PAT_STATUS_M[]   = { 1, 1, 1, 1, 1, 1 };

static const uint8_t PAT_PLAYTIME_B[] = { 0x5E, 0x5F, 0x5D, 0xC3, 0xA1, 0x00, 0x00, 0x00, 0x00, 0x89, 0x00, 0x04 };
static const uint8_t PAT_PLAYTIME_M[] = { 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1 };

static const uint8_t PAT_REPLAY_B[]   = { 0x55, 0x8B, 0xEC, 0x80, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x00, 0x75, 0x26, 0x80, 0x3D };
static const uint8_t PAT_REPLAY_M[]   = { 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1 };

enum {
    IDX_RULESETS = 0,
    IDX_STATUS   = 1,
    IDX_PLAYTIME = 2,
    IDX_REPLAY   = 3,
    PAT_COUNT    = 4
};

static const OsuPattern PATTERNS[PAT_COUNT] = {
    { PAT_RULESETS_B, PAT_RULESETS_M, sizeof(PAT_RULESETS_B), 2, 0xA1 },
    { PAT_STATUS_B,   PAT_STATUS_M,   sizeof(PAT_STATUS_B),   5, 0x1E },
    { PAT_PLAYTIME_B, PAT_PLAYTIME_M, sizeof(PAT_PLAYTIME_B), 4, 0xA1 },
    { PAT_REPLAY_B,   PAT_REPLAY_M,   sizeof(PAT_REPLAY_B),   11, 0x26 },
};

typedef struct OsuPollResult {
    int32_t  has_status;
    int32_t  status;
    int32_t  is_watching_replay;
    int32_t  has_snapshot;
    int32_t  mode;
    int32_t  score;
    uint32_t mods;
    uint16_t c300;
    uint16_t c100;
    uint16_t c50;
    uint16_t geki;
    uint16_t katu;
    uint16_t miss;
    uint16_t combo;
    uint16_t combo_max;
    int32_t  play_time_ms;
    int32_t  errors_count;
    double   accuracy;
    double   hp;
    int32_t  player_len;
    int32_t  window_title_len;
    wchar_t  player[OSU_MAX_PLAYER_CHARS];
    wchar_t  window_title[OSU_MAX_TITLE_CHARS];
} OsuPollResult;

typedef struct OsuMemReader {
    HANDLE   handle;
    uint32_t pid;

    uintptr_t addr_rulesets;
    uintptr_t addr_status;
    uintptr_t addr_playtime;
    uintptr_t addr_replay;


    uint32_t ptr_rulesets_slot;
    uint32_t ptr_status_val;
    uint32_t ptr_playtime_val;
    uint32_t ptr_replay_val;


    uint32_t cached_player_ptr;
    int32_t  cached_player_len;
    wchar_t  cached_player[OSU_MAX_PLAYER_CHARS];


    uint32_t last_err_items_ptr;
    uint32_t last_err_raw_count;
    int32_t *raw_err_buf;
    int32_t *valid_err_buf;
    int32_t  valid_err_count;


    int32_t *stashed_err_buf;
    int32_t  stashed_err_count;
} OsuMemReader;


static SRWLOCK  g_hwnd_lock       = SRWLOCK_INIT;
static uint32_t g_cached_hwnd_pid = 0;
static HWND     g_cached_hwnd     = NULL;

static int wcs_starts_with_osu_ci(const wchar_t *s) {
    if (!s) return 0;
    return ((s[0] == L'o' || s[0] == L'O') &&
            (s[1] == L's' || s[1] == L'S') &&
            (s[2] == L'u' || s[2] == L'U') &&
            (s[3] == L'!'));
}

static int trim_wide(wchar_t *buf, int len) {
    int start = 0;
    int end = len;
    while (start < end && (buf[start] == L' ' || buf[start] == L'\t' || buf[start] == L'\r' || buf[start] == L'\n')) {
        start++;
    }
    while (end > start && (buf[end - 1] == L' ' || buf[end - 1] == L'\t' || buf[end - 1] == L'\r' || buf[end - 1] == L'\n')) {
        end--;
    }
    int out_len = end - start;
    if (start > 0 && out_len > 0) {
        memmove(buf, buf + start, (size_t)out_len * sizeof(wchar_t));
    }
    buf[out_len] = L'\0';
    return out_len;
}

typedef struct EnumTitleCtx {
    uint32_t pid;
    HWND     best_hwnd;
    int      best_is_winforms;
    wchar_t  best_title[OSU_MAX_TITLE_CHARS];
    int      best_len;
} EnumTitleCtx;

static BOOL CALLBACK enum_windows_proc(HWND hwnd, LPARAM lparam) {
    EnumTitleCtx *ctx = (EnumTitleCtx *)lparam;
    DWORD wpid = 0;
    GetWindowThreadProcessId(hwnd, &wpid);
    if (wpid != ctx->pid) {
        return TRUE;
    }
    wchar_t tmp[OSU_MAX_TITLE_CHARS];
    int n = GetWindowTextW(hwnd, tmp, OSU_MAX_TITLE_CHARS);
    if (n <= 0) {
        return TRUE;
    }
    n = trim_wide(tmp, n);
    if (n < 4 || !wcs_starts_with_osu_ci(tmp)) {
        return TRUE;
    }
    wchar_t cls[128];
    int cn = GetClassNameW(hwnd, cls, 128);
    int is_wf = (cn >= 14 && wcsncmp(cls, L"WindowsForms10", 14) == 0);
    if (is_wf || !ctx->best_hwnd) {
        ctx->best_hwnd = hwnd;
        ctx->best_is_winforms = is_wf;
        memcpy(ctx->best_title, tmp, (size_t)(n + 1) * sizeof(wchar_t));
        ctx->best_len = n;
        if (is_wf) {
            return FALSE;
        }
    }
    return TRUE;
}

OSU_API int osu_window_title(uint32_t pid, wchar_t *buf, int buf_chars) {
    if (!buf || buf_chars <= 0) {
        return 0;
    }
    buf[0] = L'\0';
    if (!pid) {
        return 0;
    }

    HWND cached = NULL;
    AcquireSRWLockShared(&g_hwnd_lock);
    if (g_cached_hwnd_pid == pid && g_cached_hwnd != NULL) {
        cached = g_cached_hwnd;
    }
    ReleaseSRWLockShared(&g_hwnd_lock);

    if (cached && IsWindow(cached)) {
        DWORD wpid = 0;
        GetWindowThreadProcessId(cached, &wpid);
        if (wpid == pid) {
            int cap = buf_chars < OSU_MAX_TITLE_CHARS ? buf_chars : OSU_MAX_TITLE_CHARS;
            int n = GetWindowTextW(cached, buf, cap);
            if (n > 0) {
                n = trim_wide(buf, n);
                if (n >= 4 && wcs_starts_with_osu_ci(buf)) {
                    return n;
                }
            }
            buf[0] = L'\0';
        }
    }

    EnumTitleCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.pid = pid;
    EnumWindows(enum_windows_proc, (LPARAM)&ctx);
    if (ctx.best_len > 0) {
        AcquireSRWLockExclusive(&g_hwnd_lock);
        g_cached_hwnd_pid = pid;
        g_cached_hwnd = ctx.best_hwnd;
        ReleaseSRWLockExclusive(&g_hwnd_lock);

        int copy_n = ctx.best_len;
        if (copy_n >= buf_chars) {
            copy_n = buf_chars - 1;
        }
        memcpy(buf, ctx.best_title, (size_t)copy_n * sizeof(wchar_t));
        buf[copy_n] = L'\0';
        return copy_n;
    }

    AcquireSRWLockExclusive(&g_hwnd_lock);
    if (g_cached_hwnd_pid == pid) {
        g_cached_hwnd = NULL;
        g_cached_hwnd_pid = 0;
    }
    ReleaseSRWLockExclusive(&g_hwnd_lock);
    return 0;
}


static uint32_t g_cached_osu_pid = 0;

static int is_osu_process_handle(HANDLE h) {
    wchar_t path[512];
    DWORD sz = 512;
    if (!QueryFullProcessImageNameW(h, 0, path, &sz) || sz < 8) {
        return 0;
    }
    const wchar_t *tail = path + (sz - 8);
    if (_wcsicmp(tail, L"osu!.exe") != 0) {
        return 0;
    }
    if (sz == 8) {
        return 1;
    }
    wchar_t prev = path[sz - 9];
    return (prev == L'\\' || prev == L'/');
}

OSU_API uint32_t osu_find_pid(void) {

    uint32_t cached = g_cached_osu_pid;
    if (cached) {
        HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION | SYNCHRONIZE, FALSE, cached);
        if (h) {
            int alive = (WaitForSingleObject(h, 0) == WAIT_TIMEOUT) && is_osu_process_handle(h);
            CloseHandle(h);
            if (alive) {
                return cached;
            }
        }
        g_cached_osu_pid = 0;
    }

    DWORD pids[4096];
    DWORD needed = 0;
    if (!EnumProcesses(pids, sizeof(pids), &needed)) {
        return 0;
    }
    DWORD count = needed / sizeof(DWORD);
    for (DWORD i = 0; i < count; i++) {
        DWORD pid = pids[i];
        if (!pid) continue;
        HANDLE h = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
        if (!h) continue;
        int match = is_osu_process_handle(h);
        CloseHandle(h);
        if (match) {
            g_cached_osu_pid = (uint32_t)pid;
            return (uint32_t)pid;
        }
    }
    return 0;
}


static __forceinline int read_mem(HANDLE h, uintptr_t addr, void *dst, size_t size) {
    SIZE_T got = 0;
    return ReadProcessMemory(h, (LPCVOID)addr, dst, size, &got) && got == size;
}

static __forceinline int read_u32(HANDLE h, uintptr_t addr, uint32_t *out) {
    return read_mem(h, addr, out, sizeof(uint32_t));
}

static __forceinline int read_i32(HANDLE h, uintptr_t addr, int32_t *out) {
    return read_mem(h, addr, out, sizeof(int32_t));
}

static __forceinline int read_u8(HANDLE h, uintptr_t addr, uint8_t *out) {
    return read_mem(h, addr, out, sizeof(uint8_t));
}

static __forceinline int read_f64(HANDLE h, uintptr_t addr, double *out) {
    return read_mem(h, addr, out, sizeof(double));
}

static __forceinline uint16_t load_u16(const uint8_t *p, size_t off) {
    uint16_t v;
    memcpy(&v, p + off, sizeof(v));
    return v;
}

static __forceinline uint32_t load_u32(const uint8_t *p, size_t off) {
    uint32_t v;
    memcpy(&v, p + off, sizeof(v));
    return v;
}

static __forceinline int32_t load_i32(const uint8_t *p, size_t off) {
    int32_t v;
    memcpy(&v, p + off, sizeof(v));
    return v;
}


static int match_pattern_in_buf(
    const uint8_t *buf,
    size_t buf_len,
    const OsuPattern *pat,
    size_t *out_offset
) {
    if (buf_len < pat->len) {
        return 0;
    }
    const size_t max_start = buf_len - pat->len;
    const size_t anchor_off = pat->anchor_off;
    const uint8_t anchor = pat->anchor_byte;
    const uint8_t *p = buf + anchor_off;
    const uint8_t *end = buf + max_start + anchor_off + 1;

    while (p < end) {
        const uint8_t *hit = (const uint8_t *)memchr(p, anchor, (size_t)(end - p));
        if (!hit) {
            return 0;
        }
        size_t start = (size_t)(hit - buf) - anchor_off;
        int ok = 1;
        for (size_t i = 0; i < pat->len; i++) {
            if (pat->mask[i] && buf[start + i] != pat->bytes[i]) {
                ok = 0;
                break;
            }
        }
        if (ok) {
            *out_offset = start;
            return 1;
        }
        p = hit + 1;
    }
    return 0;
}

static int resolve_patterns(OsuMemReader *r) {
    uintptr_t found[PAT_COUNT] = { 0, 0, 0, 0 };
    int found_count = 0;

    uint8_t *buf = (uint8_t *)malloc(OSU_SCAN_CHUNK + OSU_SCAN_OVERLAP);
    if (!buf) {
        return 0;
    }

    uintptr_t address = 0;
    MEMORY_BASIC_INFORMATION mbi;
    const DWORD exec_mask =
        PAGE_EXECUTE | PAGE_EXECUTE_READ |
        PAGE_EXECUTE_READWRITE | PAGE_EXECUTE_WRITECOPY;

    while (address < 0x80000000u && found_count < PAT_COUNT) {
        SIZE_T ret = VirtualQueryEx(r->handle, (LPCVOID)address, &mbi, sizeof(mbi));
        if (!ret) {
            break;
        }
        uintptr_t base = (uintptr_t)mbi.BaseAddress;
        size_t region_size = (size_t)mbi.RegionSize;
        if (region_size == 0) {
            break;
        }
        if (mbi.State == MEM_COMMIT &&
            (mbi.Protect & exec_mask) &&
            !(mbi.Protect & (PAGE_GUARD | PAGE_NOACCESS))) {
            size_t pos = 0;
            while (pos < region_size && found_count < PAT_COUNT) {
                size_t to_read = region_size - pos;
                if (to_read > OSU_SCAN_CHUNK) {
                    to_read = OSU_SCAN_CHUNK;
                }

                size_t extra = region_size - (pos + to_read);
                if (extra > OSU_SCAN_OVERLAP) {
                    extra = OSU_SCAN_OVERLAP;
                }
                SIZE_T got = 0;
                if (ReadProcessMemory(r->handle, (LPCVOID)(base + pos), buf, to_read + extra, &got) && got > 0) {
                    for (int idx = 0; idx < PAT_COUNT; idx++) {
                        if (found[idx]) {
                            continue;
                        }
                        size_t off = 0;
                        if (match_pattern_in_buf(buf, (size_t)got, &PATTERNS[idx], &off)) {
                            found[idx] = base + pos + off;
                            found_count++;
                        }
                    }
                }
                pos += to_read;
            }
        }
        uintptr_t next = base + region_size;
        if (next <= address) {
            break;
        }
        address = next;
    }

    free(buf);

    r->addr_rulesets = found[IDX_RULESETS];
    r->addr_status   = found[IDX_STATUS];
    r->addr_playtime = found[IDX_PLAYTIME];
    r->addr_replay   = found[IDX_REPLAY];

    if (!r->addr_rulesets || !r->addr_status || !r->addr_playtime) {
        return 0;
    }


    uint32_t v = 0;
    if (read_u32(r->handle, r->addr_rulesets - 0xB, &v)) {
        r->ptr_rulesets_slot = v;
    }
    if (read_u32(r->handle, r->addr_status - 4, &v) && v >= 0x10000u && v < 0x80000000u) {
        r->ptr_status_val = v;
    }
    if (read_u32(r->handle, r->addr_playtime + 0x5, &v)) {
        r->ptr_playtime_val = v;
    }
    if (r->addr_replay && read_u32(r->handle, r->addr_replay + 0x46, &v)) {
        r->ptr_replay_val = v;
    }
    return 1;
}


OSU_API OsuMemReader *osu_reader_create(void) {
    OsuMemReader *r = (OsuMemReader *)calloc(1, sizeof(OsuMemReader));
    if (!r) {
        return NULL;
    }
    r->raw_err_buf     = (int32_t *)malloc(OSU_MAX_ERRORS * sizeof(int32_t));
    r->valid_err_buf   = (int32_t *)malloc(OSU_MAX_ERRORS * sizeof(int32_t));
    r->stashed_err_buf = (int32_t *)malloc(OSU_MAX_ERRORS * sizeof(int32_t));
    if (!r->raw_err_buf || !r->valid_err_buf || !r->stashed_err_buf) {
        free(r->raw_err_buf);
        free(r->valid_err_buf);
        free(r->stashed_err_buf);
        free(r);
        return NULL;
    }
    return r;
}

OSU_API void osu_reader_close(OsuMemReader *r) {
    if (!r) return;
    if (r->handle) {
        CloseHandle(r->handle);
        r->handle = NULL;
    }
    r->pid = 0;
    r->addr_rulesets = 0;
    r->addr_status   = 0;
    r->addr_playtime = 0;
    r->addr_replay   = 0;
    r->ptr_rulesets_slot = 0;
    r->ptr_status_val    = 0;
    r->ptr_playtime_val  = 0;
    r->ptr_replay_val    = 0;
    r->cached_player_ptr = 0;
    r->cached_player_len = 0;
    r->cached_player[0]  = L'\0';
    r->last_err_items_ptr = 0;
    r->last_err_raw_count = 0;
    r->valid_err_count    = 0;
}

OSU_API void osu_reader_destroy(OsuMemReader *r) {
    if (!r) return;
    osu_reader_close(r);
    free(r->raw_err_buf);
    free(r->valid_err_buf);
    free(r->stashed_err_buf);
    free(r);
}

OSU_API uint32_t osu_reader_pid(const OsuMemReader *r) {
    return r ? r->pid : 0;
}

OSU_API int osu_reader_is_attached(const OsuMemReader *r) {
    return (r && r->handle && r->pid && r->addr_rulesets && r->addr_status && r->addr_playtime) ? 1 : 0;
}

OSU_API int osu_reader_attach(OsuMemReader *r) {
    if (!r) return 0;

    if (r->handle && r->pid) {
        DWORD wr = WaitForSingleObject(r->handle, 0);
        if (wr != WAIT_TIMEOUT) {
            osu_reader_close(r);
            return 0;
        }
        if (r->addr_rulesets && r->addr_status && r->addr_playtime) {
            return 1;
        }
        osu_reader_close(r);
    }

    uint32_t pid = osu_find_pid();
    if (!pid) {
        return 0;
    }
    HANDLE h = OpenProcess(PROCESS_QUERY_INFORMATION | PROCESS_VM_READ | SYNCHRONIZE, FALSE, pid);
    if (!h) {
        return 0;
    }
    r->handle = h;
    r->pid = pid;
    if (!resolve_patterns(r)) {
        osu_reader_close(r);
        return 0;
    }
    return 1;
}


static int read_hit_errors_from_base(OsuMemReader *r, uint32_t errors_base) {
    if (!errors_base) {
        r->last_err_items_ptr = 0;
        r->last_err_raw_count = 0;
        r->valid_err_count = 0;
        return 0;
    }
    uint8_t hdr[12];
    if (!read_mem(r->handle, (uintptr_t)(errors_base + 0x4), hdr, sizeof(hdr))) {
        r->last_err_items_ptr = 0;
        r->last_err_raw_count = 0;
        r->valid_err_count = 0;
        return 0;
    }
    uint32_t items = load_u32(hdr, 0);
    uint32_t size  = load_u32(hdr, 8);
    if (!items || size == 0 || size > OSU_MAX_ERRORS) {
        r->last_err_items_ptr = items;
        r->last_err_raw_count = 0;
        r->valid_err_count = 0;
        return 0;
    }

    if (items == r->last_err_items_ptr && size == r->last_err_raw_count) {

        return r->valid_err_count;
    }

    if (items == r->last_err_items_ptr && size > r->last_err_raw_count) {

        uint32_t prev = r->last_err_raw_count;
        uint32_t delta = size - prev;
        if (read_mem(r->handle, (uintptr_t)(items + 0x8 + prev * 4u),
                     r->raw_err_buf + prev, (size_t)delta * sizeof(int32_t))) {
            int32_t vc = r->valid_err_count;
            for (uint32_t i = prev; i < size; i++) {
                int32_t v = r->raw_err_buf[i];
                if (v >= -10000 && v <= 10000) {
                    r->valid_err_buf[vc++] = v;
                }
            }
            r->last_err_raw_count = size;
            r->valid_err_count = vc;
            return vc;
        }
    }


    if (!read_mem(r->handle, (uintptr_t)(items + 0x8),
                  r->raw_err_buf, (size_t)size * sizeof(int32_t))) {
        r->last_err_items_ptr = 0;
        r->last_err_raw_count = 0;
        r->valid_err_count = 0;
        return 0;
    }
    int32_t vc = 0;
    for (uint32_t i = 0; i < size; i++) {
        int32_t v = r->raw_err_buf[i];
        if (v >= -10000 && v <= 10000) {
            r->valid_err_buf[vc++] = v;
        }
    }
    r->last_err_items_ptr = items;
    r->last_err_raw_count = size;
    r->valid_err_count = vc;
    return vc;
}


OSU_API int osu_reader_poll(OsuMemReader *r, OsuPollResult *out, uint32_t flags) {
    if (!r || !out) return 0;
    memset(out, 0, sizeof(*out));
    out->hp = 1.0;

    if (!r->handle || !r->pid) {
        return 0;
    }

    if (flags & OSU_POLL_WITH_TITLE) {
        out->window_title_len = osu_window_title(r->pid, out->window_title, OSU_MAX_TITLE_CHARS);
    }


    uint32_t status_ptr = r->ptr_status_val;
    if (!status_ptr && r->addr_status) {
        uint32_t p = 0;
        if (read_u32(r->handle, r->addr_status - 4, &p) && p >= 0x10000u && p < 0x80000000u) {
            r->ptr_status_val = p;
            status_ptr = p;
        }
    }
    if (status_ptr) {
        uint32_t st = 0;
        if (read_u32(r->handle, (uintptr_t)status_ptr, &st) && st <= 100u) {
            out->has_status = 1;
            out->status = (int32_t)st;
        }
    }


    if (r->ptr_replay_val) {
        uint8_t rep = 0;
        if (read_u8(r->handle, (uintptr_t)r->ptr_replay_val, &rep)) {
            out->is_watching_replay = rep ? 1 : 0;
        }
    } else if (r->addr_replay) {
        uint32_t p = 0;
        uint8_t rep = 0;
        if (read_u32(r->handle, r->addr_replay + 0x46, &p) && p) {
            r->ptr_replay_val = p;
            if (read_u8(r->handle, (uintptr_t)p, &rep)) {
                out->is_watching_replay = rep ? 1 : 0;
            }
        }
    }

    if (!out->has_status) {
        return 1;
    }
    if ((flags & OSU_POLL_ONLY_PLAY) && (out->status != OSU_STATUS_PLAY || out->is_watching_replay)) {

        return 1;
    }


    if (!r->ptr_rulesets_slot) {
        uint32_t slot = 0;
        if (read_u32(r->handle, r->addr_rulesets - 0xB, &slot)) {
            r->ptr_rulesets_slot = slot;
        }
    }
    if (!r->ptr_rulesets_slot) {
        return 1;
    }
    uint32_t ruleset = 0;
    if (!read_u32(r->handle, (uintptr_t)(r->ptr_rulesets_slot + 0x4), &ruleset) || !ruleset) {
        return 1;
    }
    uint32_t gameplay = 0;
    if (!read_u32(r->handle, (uintptr_t)(ruleset + 0x64), &gameplay) || !gameplay) {
        return 1;
    }
    uint8_t gp_block[20];
    if (!read_mem(r->handle, (uintptr_t)(gameplay + 0x38), gp_block, sizeof(gp_block))) {
        return 1;
    }
    uint32_t score_base = load_u32(gp_block, 0x00);
    uint32_t hp_base    = load_u32(gp_block, 0x08);
    uint32_t acc_base   = load_u32(gp_block, 0x10);
    if (!score_base) {
        return 1;
    }


    double hp = 1.0;
    if (hp_base) {
        if (!read_f64(r->handle, (uintptr_t)(hp_base + 0x1C), &hp)) {
            hp = 1.0;
        }
    }
    double acc = 0.0;
    if (acc_base) {
        if (!read_f64(r->handle, (uintptr_t)(acc_base + 0x0C), &acc)) {
            acc = 0.0;
        }
    }


    uint8_t sb[122];
    if (!read_mem(r->handle, (uintptr_t)(score_base + 0x1C), sb, sizeof(sb))) {
        return 1;
    }
    uint32_t mods_ptr        = load_u32(sb, 0x00);
    uint32_t player_ptr      = load_u32(sb, 0x0C);
    uint32_t errors_base     = load_u32(sb, 0x1C);
    int32_t  score_processor = load_i32(sb, 0x38);
    int32_t  mode            = load_i32(sb, 0x48);
    uint16_t combo_max       = load_u16(sb, 0x4C);
    int32_t  score_v1        = load_i32(sb, 0x5C);
    uint16_t c100            = load_u16(sb, 0x6C);
    uint16_t c300            = load_u16(sb, 0x6E);
    uint16_t c50             = load_u16(sb, 0x70);
    uint16_t geki            = load_u16(sb, 0x72);
    uint16_t katu            = load_u16(sb, 0x74);
    uint16_t miss            = load_u16(sb, 0x76);
    uint16_t combo_cur       = load_u16(sb, 0x78);

    int32_t score = score_v1;
    if (score_processor) {
        int32_t sv2 = 0;
        if (read_i32(r->handle, (uintptr_t)(ruleset + 0xF8), &sv2)) {
            score = sv2;
        } else {
            score = 0;
        }
    }


    uint32_t mods = 0;
    if (mods_ptr) {
        uint8_t mb[8];
        if (read_mem(r->handle, (uintptr_t)(mods_ptr + 0x8), mb, sizeof(mb))) {
            mods = load_u32(mb, 4) ^ load_u32(mb, 0);
        }
    }


    if (player_ptr) {
        if (player_ptr != r->cached_player_ptr) {
            r->cached_player_ptr = player_ptr;
            r->cached_player_len = 0;
            r->cached_player[0] = L'\0';
            uint32_t plen = 0;
            if (read_u32(r->handle, (uintptr_t)(player_ptr + 4), &plen) &&
                plen > 0 && plen < 100) {
                if (read_mem(r->handle, (uintptr_t)(player_ptr + 8),
                             r->cached_player, (size_t)plen * sizeof(wchar_t))) {
                    r->cached_player[plen] = L'\0';
                    r->cached_player_len = (int32_t)plen;
                }
            }
        }
        if (r->cached_player_len > 0) {
            memcpy(out->player, r->cached_player, (size_t)(r->cached_player_len + 1) * sizeof(wchar_t));
            out->player_len = r->cached_player_len;
        }
    }


    int32_t play_time = 0;
    if (r->ptr_playtime_val) {
        read_i32(r->handle, (uintptr_t)r->ptr_playtime_val, &play_time);
    }


    int32_t err_cnt = read_hit_errors_from_base(r, errors_base);

    out->has_snapshot = 1;
    out->mode         = mode;
    out->score        = score;
    out->mods         = mods;
    out->c300         = c300;
    out->c100         = c100;
    out->c50          = c50;
    out->geki         = geki;
    out->katu         = katu;
    out->miss         = miss;
    out->combo        = combo_cur;
    out->combo_max    = combo_max;
    out->play_time_ms = play_time;
    out->errors_count = err_cnt;
    out->accuracy     = acc;
    out->hp           = hp;
    return 1;
}


OSU_API void osu_reader_stash_errors(OsuMemReader *r) {
    if (!r) return;
    int32_t n = r->valid_err_count;
    if (n > 0) {
        memcpy(r->stashed_err_buf, r->valid_err_buf, (size_t)n * sizeof(int32_t));
    }
    r->stashed_err_count = n;
}

OSU_API void osu_reader_clear_stashed_errors(OsuMemReader *r) {
    if (!r) return;
    r->stashed_err_count = 0;
}

OSU_API int osu_reader_copy_errors(const OsuMemReader *r, int32_t *out_buf, int max_count) {
    if (!r || !out_buf || max_count <= 0) return 0;
    int n = r->valid_err_count;
    if (n > max_count) n = max_count;
    if (n > 0) {
        memcpy(out_buf, r->valid_err_buf, (size_t)n * sizeof(int32_t));
    }
    return n;
}

OSU_API void osu_calc_error_stats(
    const int32_t *errors,
    int count,
    uint32_t mods,
    double window_ms,
    int *has_ur,
    double *out_ur,
    int *out_early,
    int *out_late
) {
    int early = 0;
    int late  = 0;
    double sum = 0.0;
    int valid = 0;

    if (errors && count > 0) {
        for (int i = 0; i < count; i++) {
            int32_t v = errors[i];
            if (v < -10000 || v > 10000) continue;
            double dv = (double)v;
            sum += dv;
            valid++;
            if (dv < -window_ms) {
                early++;
            } else if (dv > window_ms) {
                late++;
            }
        }
    }

    if (out_early) *out_early = early;
    if (out_late)  *out_late  = late;

    if (valid < 2) {
        if (has_ur) *has_ur = 0;
        if (out_ur) *out_ur = 0.0;
        return;
    }

    double mean = sum / (double)valid;
    double var_sum = 0.0;
    for (int i = 0; i < count; i++) {
        int32_t v = errors[i];
        if (v < -10000 || v > 10000) continue;
        double d = (double)v - mean;
        var_sum += d * d;
    }
    double ur = sqrt(var_sum / (double)valid) * 10.0;
    if ((mods & (OSU_MOD_DT | OSU_MOD_NC)) != 0u) {
        ur /= 1.5;
    } else if ((mods & OSU_MOD_HT) != 0u) {
        ur *= 1.33;
    }
    ur = floor(ur * 100.0 + 0.5) / 100.0;

    if (has_ur) *has_ur = 1;
    if (out_ur) *out_ur = ur;
}

OSU_API void osu_reader_calc_stashed_stats(
    const OsuMemReader *r,
    uint32_t mods,
    double window_ms,
    int *has_ur,
    double *out_ur,
    int *out_early,
    int *out_late
) {
    if (!r) {
        if (has_ur) *has_ur = 0;
        if (out_ur) *out_ur = 0.0;
        if (out_early) *out_early = 0;
        if (out_late) *out_late = 0;
        return;
    }
    osu_calc_error_stats(
        r->stashed_err_buf, r->stashed_err_count,
        mods, window_ms, has_ur, out_ur, out_early, out_late
    );
}
