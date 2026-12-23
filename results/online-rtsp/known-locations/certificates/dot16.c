/* Untrusted, local witness generator only. All products are signed,
   exact 128-bit. At the checked bounds 16*(256*10^14)^2 < 2^114.
   Return error codes on malformed inputs. No external I/O. */
#include <stdint.h>
#include <stddef.h>
#include <limits.h>

int dot16(const int64_t *points, int n, const int64_t *rows, int m, int64_t *out)
{
    const int64_t offset = INT64_C(25600000000000000);
    const int64_t step = INT64_C(10000000000000000);
    if (!points || !rows || !out || n<=0 || n>2048 || m<=0 || m>4096) return 1;
    for (int i=0; i<n*16; ++i) if (points[i] < -offset || points[i] > offset) return 2;
    for (int i=0; i<m*16; ++i) if (rows[i] < -offset || rows[i] > offset) return 3;
    for (int i=0; i<n; ++i) {
        __int128 top = -((__int128)1 << 120);
        const int64_t *x = points+i*16;
        for (int j=0; j<m; ++j) {
            const int64_t *y = rows+j*16;
            __int128 value=0;
            for (int k=0; k<16; ++k) value += (__int128)x[k]*y[k];
            if (value>top) top=value;
        }
        top += 16*(2*offset+1);
        __int128 up=top/step+(top%step>0);
        if (up<INT64_MIN || up>INT64_MAX) return 4;
        out[i]=(int64_t)up;
    }
    return 0;
}

