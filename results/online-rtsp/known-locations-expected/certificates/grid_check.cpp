// Independent full-grid certificate check. C++17 with 128-bit integers.
// The only shared calculation is prices.hpp: its normalized one-variable
// curves, including directed endpoint rounding, gains and excess charges.
// Compile with -O3 -std=c++17. All proof checks remain enabled under -DNDEBUG.
#include "prices.hpp"
#include <charconv>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <utility>

namespace {
using i64 = std::int64_t;
using wide = __int128_t;
constexpr i64 million = 1000000;
constexpr i64 limit = 150000000;
constexpr i64 row_limit = 10000000;
constexpr i64 scale = 1000000000;
constexpr i64 ticks = 3200000000000LL;
constexpr i64 ticks_per_length = ticks / 100000000;
constexpr i64 steps = 8192;
constexpr i64 work = 819200;
constexpr i64 height_unit = i64(1) << 27;
static_assert(UNIT == work && POINT == height_unit && WORK == steps && SU == 100);
static_assert(TIME == ticks && SB == ticks_per_length && LUNIT == 100000000);

[[noreturn]] void fail(const std::string &msg) { throw std::runtime_error(msg); }
#define REQUIRE(x) do { if (!(x)) fail("check failed at line " + std::to_string(__LINE__) + ": " #x); } while (false)

i64 ceil_nonneg(wide x, wide y) {
    REQUIRE(x >= 0 && y > 0);
    wide q = x / y + (x % y != 0);
    REQUIRE(q <= std::numeric_limits<i64>::max());
    return static_cast<i64>(q);
}
std::string load_file(const char *name) {
    std::ifstream f(name, std::ios::binary | std::ios::ate);
    REQUIRE(f.good());
    const auto size = f.tellg();
    REQUIRE(size > 0 && size <= 512 * 1024);
    std::string bytes(static_cast<std::size_t>(size), '\0');
    f.seekg(0);
    REQUIRE(f.read(bytes.data(), size));
    REQUIRE(f.peek() == std::char_traits<char>::eof() && !f.bad());
    return bytes;
}

// Canonical ASCII field syntax. Keep all parsed values bounded before use.
struct Scanner {
    const char *p, *stop;
    explicit Scanner(const std::string &s): p(s.data()), stop(p+s.size()) {}
    void expect(char c) { REQUIRE(p != stop && *p == c); ++p; }
    void tag(const char *t) { while (*t) expect(*t++); }
    i64 number(i64 low, i64 high, char sep = ' ') {
        REQUIRE(p != stop && *p >= '0' && *p <= '9');
        i64 n = 0;
        auto r = std::from_chars(p, stop, n);
        REQUIRE(r.ec == std::errc{} && n >= low && n <= high);
        REQUIRE(*p != '0' || r.ptr == p+1);
        p = r.ptr;
        expect(sep);
        return n;
    }
    int small(int low, int high, char sep = ' ') {
        return static_cast<int>(number(low, high, sep));
    }
};

struct Band { i64 beta, left, right, weight; };
using Ticket = std::pair<int,i64>;
using Menu = std::vector<Ticket>;
struct Node { i64 r; std::vector<Menu> menus; };

struct Profile {
    i64 x[2], rho, divisor, eps, phase_grid, n, slices, bands_grid;
    i64 P0, P1, unit, phase_step, period, shift;
    int inner, outer;
    std::vector<Code> actions;
    std::vector<Band> bands;
    std::vector<Node> nodes;

    explicit Profile(const std::string &bytes) {
        Scanner s(bytes);
        s.tag("16401\n");
        x[0] = s.number(0, 999999);
        x[1] = s.number(x[0]+1, million);
        rho = s.number(1, 1000);
        divisor = s.number(1750, 3500);
        eps = s.number(500000, 500000);
        inner = s.small(18, 18);
        outer = s.small(32, 32);
        phase_grid = s.number(2500, 5000);
        n = s.number(2560, 4000);
        slices = s.number(160, 180);
        bands_grid = s.number(80, 80, '\n');
        REQUIRE(ticks % phase_grid == 0 && ticks % n == 0 && n % bands_grid == 0);
        REQUIRE((divisor == 3500 && phase_grid == 5000 && n == 4000 && slices == 180)
             || (divisor == 2500 && phase_grid == 3200 && n == 2560 && slices == 160)
             || (divisor == 1750 && phase_grid == 2500 && n == 2560 && slices == 160));
        P0 = (x[0] + 1500*rho) * (ticks/million);
        P1 = ceil_nonneg((x[1] + 1500*rho)*10*(divisor+1), divisor)*(ticks/10000000);
        REQUIRE(P0 >= ticks/2 && P1 >= P0 && P1 <= 3*ticks);
        REQUIRE(phase_grid*P0 < (16000-inner-outer)*ticks);
        if (x[1] == million) REQUIRE(rho == 1000 && P1 > ticks + 3*ticks/2);
        unit = ticks/n;
        phase_step = ticks/phase_grid;
        period = phase_grid/std::gcd(phase_grid,n);
        shift = n/std::gcd(phase_grid,n);
        REQUIRE(period*phase_step == shift*unit);
        const int ac = s.small(1,300);
        const int bc = s.small(0,2500);
        const int nc = s.small(2,300,'\n');
        for (int i=0; i<ac; ++i) {
            int f = s.small(2,19);
            int c = s.small(0,1000);
            int v = s.small(0,150);
            int u = s.small(0,120,'\n');
            REQUIRE(c%50 == 0);
            if (f == 2 || f == 3) REQUIRE(v == 0 && u == 0);
            else if (f == 4) REQUIRE(c <= 900);
            else {
                REQUIRE(f == 13 || f == 17 || f == 19);
                REQUIRE(c >= 100 && c <= 900 && v <= 140);
                REQUIRE(u <= (f == 17 ? 100 : 0));
            }
            actions.push_back({f,c,v,u});
        }
        i64 sum = 0;
        for (int i=0; i<bc; ++i) {
            i64 b = s.number(1,bands_grid);
            i64 a = s.number(b,bands_grid-1);
            i64 end = s.number(a+1,bands_grid);
            i64 w = s.number(1,scale,'\n');
            REQUIRE(100*b <= 89*bands_grid && 2000*b < 3*rho*bands_grid);
            sum += w;
            REQUIRE(sum <= scale);
            bands.push_back({b,a,end,w});
        }
        for (int i=0; i<nc; ++i) {
            i64 r = s.number(i ? nodes.back().r+1 : eps,limit,'\n');
            Node node{r, std::vector<Menu>(inner+outer)};
            for (auto &menu : node.menus) {
                REQUIRE(s.p != s.stop);
                bool empty = *s.p == '0';
                int count = s.small(0,ac,empty?'\n':' ');
                int last = -1;
                i64 mass = 0;
                for (int j=0; j<count; ++j) {
                    last = s.small(last+1,ac-1);
                    i64 tickets = s.number(1,row_limit,j+1 == count?'\n':' ');
                    menu.emplace_back(last,tickets);
                    mass += tickets;
                }
                REQUIRE(mass <= row_limit);
            }
            nodes.push_back(std::move(node));
        }
        REQUIRE(s.p == s.stop && nodes.front().r == eps && nodes.back().r == limit);
    }
    std::string header() const {
        std::ostringstream s;
        s << "PROFILE " << x[0] << ' ' << x[1] << ' ' << rho << ' ' << divisor
          << ' ' << eps << ' ' << n << ' ' << bands_grid << '\n';
        return s.str();
    }
};

// Input-dependent statistics are recomputed. The supplied output never
// determines a loop bound, a price, an arithmetic decision or a cache entry.
struct Stats {
    i64 reps = 0, cells = 0, tickets = 0, runs = 0, curves = 0;
    i64 base_runs = 0, shifted_tickets = 0, rep_bins = 0;
};

struct Library {
    const Profile &p;
    Stats &stats;
    std::vector<std::unique_ptr<Curve>> bank;
    std::vector<std::pair<int,int>> visited;
    Library(const Profile &profile, Stats &s):
        p(profile), stats(s), bank(p.actions.size()*(steps+1)) {}
    const Curve &curve(int action, int quota) {
        auto &entry = bank[action*(steps+1)+quota];
        if (!entry) {
            static const Unary functions;
            Prices calculator{functions,static_cast<int>(p.slices)};
            Code code = p.actions[action];
            entry = std::make_unique<Curve>();
            calculator.make(*entry,quota,code);
            auto &c = *entry;
            REQUIRE(c.built && c.gain >= -height_unit && c.gain <= 2*height_unit);
            REQUIRE(c.excess >= 0 && c.excess <= 2*height_unit);
            int last = 0;
            for (auto seg : c.line) {
                REQUIRE(seg.end > last && seg.end <= 100*quota);
                REQUIRE(seg.upper1 >= 0 && seg.upper0 >= seg.upper1 && seg.upper0 < 12*height_unit);
                last = seg.end;
            }
            REQUIRE(last == 100*quota && c.line.size() <= 500);
            visited.emplace_back(action,quota);
            ++stats.curves;
        }
        return *entry;
    }
    void write_order(const char *file) const {
        // Refuse to overwrite an input, a prior receipt or any other file.
        auto f = std::fopen(file,"wx");
        REQUIRE(f);
        for (auto [a,q] : visited) REQUIRE(std::fprintf(f,"%d %d\n",a,q) > 0);
        REQUIRE(std::fclose(f) == 0);
    }
};

// In countdown order. mass is the measure of earlier windows, not elapsed
// clock time. At a grid point v inside a window we have z*r=v-(left-mass).
struct Window { i64 left, right, mass; };
struct Schedule {
    std::array<Window,6> slots{};
    int count = 0, quota = 0;
    Schedule(const Profile &p, i64 r, i64 m, i64 u, i64 v, bool inside) {
        i64 mass = 0;
        REQUIRE(0 <= u && u < v && v <= p.P0);
        for (int k=0; k<7; ++k) {
            i64 end = (inside && k==0) ? u : v+k*p.P1;
            if (end >= ticks+m) break;
            i64 a = std::max<i64>(0,end-m);
            i64 b = std::min(ticks,end);
            if (b <= a) continue;
            REQUIRE(count < 6 && a >= mass && (!count || a >= slots[count-1].right));
            slots[count++] = {a,b,mass};
            mass += b-a;
        }
        REQUIRE(6*p.P1 >= ticks+m && mass <= ticks);
        quota = static_cast<int>(std::min(steps,(mass*steps)/(r*ticks_per_length)));
    }
};

// Integer interpolation. Here 0 <= a < 12*2^27, 0 <= b <= c < 2^50.
// Avoid a wide division when the numerator fits an unsigned 64-bit word.
inline i64 interpolation(i64 a, i64 b, i64 c) {
    const auto prod = static_cast<__uint128_t>(a)*static_cast<std::uint64_t>(b);
    if ((prod >> 64) == 0)
        return static_cast<i64>(static_cast<std::uint64_t>(prod)/static_cast<std::uint64_t>(c));
    return static_cast<i64>(prod/static_cast<std::uint64_t>(c));
}

// Scatter the SECOND difference of each price sequence. At a transition
// from the old extrapolated value y to value u and from drop d to f,
// the two impulses are u-y at j and y-u+d-f at j+1.
struct Histogram {
    const Profile &p;
    Stats &stats;
    std::vector<wide> direct, translated;
    wide base = 0, gross = 0, excess = 0;
    explicit Histogram(const Profile &profile, Stats &s):
        p(profile), stats(s), direct(p.n+1), translated(2*p.n+p.shift+1) {}
    void reset() {
        std::fill(direct.begin(),direct.end(),0);
        std::fill(translated.begin(),translated.end(),0);
        base = gross = excess = 0;
    }

    // There is one common time unit for all products below. Divide both
    // Q*(v-left+mass) and end*r*32000 by gcd(Q,32000)=6400.
    // Invert the work endpoints to find the last included time index.
    template<bool repeated>
    void post(const Schedule &s, const Curve &c, i64 r, i64 weight, i64 copies) {
        constexpr i64 zscale = work/6400;
        const i64 R = r*(ticks_per_length/6400), step = p.unit*zscale;
        const i64 target = R*100*s.quota;
        const i64 skip = repeated ? p.shift*copies : 0;
        const wide total_weight = wide(weight)*copies;
        REQUIRE(weight > 0 && copies >= 1 && target > 0 && skip <= p.n+p.shift);
        if constexpr (repeated) {
            REQUIRE(s.count && s.slots[0].left > 0);
            stats.shifted_tickets += copies-1;
        }
        stats.tickets += copies;
        gross += total_weight*c.gain;
        excess += total_weight*c.excess;
        auto *events = repeated ? translated.data() : direct.data();
        i64 cursor = 0, predicted = 0, previous_drop = 0, segments = 0;
        std::size_t chord = 0;
        auto change = [&](i64 value, i64 drop) {
            if constexpr (repeated) {
                if (cursor == 0) {
                    // Extend the initial hold indefinitely to the left.
                    REQUIRE(drop == 0);
                    base += total_weight*value;
                    return;
                }
            }
            const i64 jump = value-predicted;
            const wide rise = wide(weight)*jump;
            const wide fall = wide(weight)*(jump+drop-previous_drop);
            events[cursor] += rise;
            events[cursor+1] -= fall;
            if constexpr (repeated) {
                events[cursor+skip] -= rise;
                events[cursor+skip+1] += fall;
            }
        };

        // A gap is constant. A window is the restriction of translated
        // chords, with the smaller-work side owning each common endpoint.
        for (int k=0; k<s.count && cursor<p.n; ++k) {
            const auto win = s.slots[k];
            const i64 offset = zscale*(win.left-win.mass);
            // A new run starts strictly before the window closes. A run
            // already in progress may charge its endpoint, even at quota.
            const i64 last_start = (win.right-1)/p.unit;
            const i64 last = std::min(p.n-1,win.right/p.unit);
            const i64 held = zscale*win.mass;
            if (held >= target) break;
            auto emit = [&](i64 z, i64 end, bool moving) {
                while (R*c.line[chord].end < z) ++chord;
                const Segment item = c.line[chord];
                const i64 lower = chord ? R*c.line[chord-1].end : 0;
                const i64 upper = R*item.end;
                if (moving) end = std::min(end,(offset+upper)/step);
                REQUIRE(cursor <= end && end < p.n && lower <= z && z <= upper);
                const i64 dy = item.upper0-item.upper1;
                const i64 value = item.upper0-interpolation(dy,z-lower,upper-lower);
                const i64 drop = (moving && end>cursor)
                    ? interpolation(dy,step,upper-lower) : 0;
                change(value,drop);
                predicted = value-(end-cursor+1)*drop;
                previous_drop = drop;
                cursor = end+1;
                ++segments;
            };
            if (cursor*p.unit < win.left) emit(held,win.left/p.unit,false);
            while (cursor <= last_start) {
                const i64 z = step*cursor-offset;
                if (z >= target) break;
                emit(z,last,true);
            }
            if (cursor <= last_start) break;
        }
        if (cursor < p.n) change(0,0);
        stats.runs += segments*copies;
        stats.base_runs += segments;
    }

    // Undo the finite progression of translations, then integrate twice.
    template<class Visitor> void visit(Visitor visitor) {
        wide first = 0, level = base;
        for (i64 j=0; j<p.n; ++j) {
            if (j >= p.shift) translated[j] += translated[j-p.shift];
            first += direct[j]+translated[j];
            level += first;
            REQUIRE(level >= 0 && level <= wide(3)*ticks*row_limit*12*height_unit);
            visitor(j,level);
        }
    }
};

// Scale once to 10^-10, then by lambda_0/10. Reject out-of-range money
// before narrowing, including negative signs in the lower-bound direction.
i64 integral(wide numerator, i64 divisor, bool down) {
    constexpr wide denominator = wide(ticks)*row_limit*height_unit;
    constexpr i64 ulp = 10*scale;
    static_assert(denominator % ulp == 0);
    const wide x = down ? -numerator : numerator;
    constexpr wide step = denominator/ulp;
    const wide p = x/step + (x%step>0);
    const wide q = p*divisor;
    const i64 d = 10*(divisor+1);
    const wide answer = q/d + (q%d>0);
    REQUIRE(answer >= -40*scale && answer <= 40*scale);
    return static_cast<i64>(down ? -answer : answer);
}

// The comparison bands are evaluated on their own native grid. Internal
// coefficients are summed directly on each band, without range updates.
struct Endpoint {
    const Profile &p;
    const i64 x;
    std::vector<i64> internal, external, best;
    i64 income = 0, premium = 0;
    Endpoint(const Profile &profile, i64 at):
        p(profile), x(at), internal(p.bands_grid), external(p.n), best(p.n,-200*scale) {
        wide beta_mass = 0;
        const i64 h = p.n/p.bands_grid;
        for (auto band : p.bands) {
            const auto [b,a,end,w] = band;
            const i64 d = end-a;
            beta_mass += w*b;
            if (d>1) {
                // x/2 * min(beta/duration, 3*rho/2).
                const i64 cap = std::min(2000*b,3*p.rho*d);
                premium += ceil_nonneg(wide(w)*x*cap,wide(4000)*d*million);
            }
            // Piecewise affine external price, evaluated at every left end.
            for (i64 j=0; j<end*h; ++j) {
                if (j < b*h) external[j] += ceil_nonneg(w*b,p.bands_grid);
                else if (j < a*h) external[j] += ceil_nonneg(w*b,2*p.bands_grid);
                else {
                    const i64 distance = p.n*x+million*(end*h-j);
                    external[j] += ceil_nonneg(wide(w)*b*distance,wide(2)*d*p.n*million);
                }
            }
        }
        income = static_cast<i64>((beta_mass*x)/(2*million*p.bands_grid));
    }
    void select(i64 r) {
        std::fill(internal.begin(),internal.end(),0);
        // Evaluate max(length lower bound, 3*duration/2) in units
        // 1/(2*bands_grid*U), with lower bound 0 for the tiny group.
        const i64 U = 100000000*(p.divisor+1);
        const i64 l = (r == p.eps) ? 0 : r*p.divisor;
        for (auto [b,a,end,w] : p.bands) {
            const i64 d = end-a;
            i64 used = 2*p.bands_grid*l;
            if (d > 1) used = std::max(used,3*d*U);
            const i64 uncovered = 2000*b*U-p.rho*used;
            if (uncovered <= 0) continue;
            const auto cost = ceil_nonneg(wide(w)*x*uncovered,wide(4000)*d*U*million);
            for (i64 i=a; i<end; ++i) internal[i] += cost;
        }
    }
    void observe(i64 j, i64 cost, i64 gain) {
        const auto debit = internal[(j*p.bands_grid)/p.n];
        best[j] = std::max(best[j],2*(cost+debit)-3*gain);
    }
    void output(std::ostream &out,i64 minimum) {
        i64 total = 0;
        for (i64 j=0; j<p.n; ++j) {
            best[j] = std::max(2*external[j],best[j]+3*minimum);
            total += best[j];
        }
        out << "END " << x << ' ' << income << ' ' << premium << ' '
            << best[0] << ' ' << total << "\nPRICES";
        for (auto f : best) out << ' ' << f;
        out << '\n';
    }
};

struct Audit {
    const Profile &p;
    Stats stats;
    Library library;
    Histogram histogram;
    Endpoint left, right;
    i64 minimum = 100*scale, maximum = -100*scale, where = 0, peak = -100*scale;
    explicit Audit(const Profile &profile):
        p(profile), library(p,stats), histogram(p,stats), left(p,p.x[0]), right(p,p.x[1]) {}

    // Dense accumulation followed by a single floor for each action.
    Menu interpolate(const Node &a, const Node &b, int row, i64 r) const {
        if (r == a.r) return a.menus[row];
        if (r == b.r) return b.menus[row];
        REQUIRE(a.r < r && r < b.r);
        std::array<i64,300> mass{};
        for (auto [id,w] : a.menus[row]) mass[id] += (b.r-r)*w;
        for (auto [id,w] : b.menus[row]) mass[id] += (r-a.r)*w;
        Menu answer;
        i64 total = 0;
        for (int i=0; i<static_cast<int>(p.actions.size()); ++i) {
            const auto weight = mass[i]/(b.r-a.r);
            if (weight) answer.emplace_back(i,weight);
            total += weight;
        }
        REQUIRE(total <= row_limit);
        return answer;
    }

    void row(i64 r, i64 m, i64 start, i64 stop, bool inside, const Menu &offers) {
        auto batch = [&](i64 a, i64 b, i64 copies) {
            Schedule t(p,r,m,a,b,inside);
            REQUIRE(t.quota > 0 && t.quota <= steps);
            for (auto [id,w] : offers) {
                const auto &c = library.curve(id,t.quota);
                const i64 weight = w*(b-a);
                if (copies == 1) histogram.post<false>(t,c,r,weight,1);
                else histogram.post<true>(t,c,r,weight,copies);
            }
        };
        // For an exterior row, increasing a full cell's right endpoint by
        // period*phase_step translates every unclipped window by shift bins.
        // If quota stays fixed the cut at v=1 removes only unused work.
        // The translated sequence has its initial hold extended on the left.
        // The last cell (possibly short) is handled with its actual width.
        i64 group_start = start, size = 0;
        int group_quota = 0;
        auto flush = [&]() {
            for (i64 t=0; t<std::min(p.period,size); ++t) {
                const i64 u = group_start+t*p.phase_step;
                const i64 count = 1+(size-t-1)/p.period;
                batch(u,u+p.phase_step,count);
            }
            size = 0;
        };
        for (i64 a=start; a<stop; a+=p.phase_step) {
            const i64 b = std::min(a+p.phase_step,stop);
            Schedule t(p,r,m,a,b,inside);
            if (!inside && size && (b-a < p.phase_step || t.quota != group_quota)) flush();
            if (t.quota == 0) continue;
            ++stats.cells;
            if (inside || b-a < p.phase_step) {
                batch(a,b,1);
            } else {
                if (!size) { group_start = a; group_quota = t.quota; }
                ++size;
            }
        }
        flush();
    }
    void representative(i64 r, const Node &a, const Node &b) {
        histogram.reset();
        const i64 m = r*(ticks_per_length/1000)*p.rho;
        REQUIRE(m <= p.P0);
        // Form all row boundaries, including the joint at m exactly once.
        std::array<i64,51> walls{};
        for (int i=0; i<=p.inner; ++i) walls[i] = (i*m)/p.inner;
        for (int i=1; i<=p.outer; ++i)
            walls[p.inner+i] = std::min(p.P0,m+(i*ticks)/p.outer);
        for (int i=r==p.eps ? p.inner : 0; i<p.inner+p.outer; ++i) {
            if (walls[i] == walls[i+1]) continue;
            const auto offers = interpolate(a,b,i,r);
            if (!offers.empty()) row(r,m,walls[i],walls[i+1],i<p.inner,offers);
        }
        const auto gain = integral(histogram.gross,p.divisor,true);
        const auto fee = integral(histogram.excess,p.divisor,false);
        if (gain < minimum) { minimum = gain; where = r; }
        maximum = std::max(maximum,gain);
        peak = std::max(peak,3*gain+2*fee);
        left.select(r);
        right.select(r);
        histogram.visit([&](i64 j,wide raw) {
            const auto cost = integral(raw,p.divisor,false);
            left.observe(j,cost,gain);
            right.observe(j,cost,gain);
        });
        stats.rep_bins += p.n;
        ++stats.reps;
    }
    std::string run() {
        std::size_t k = 1;
        for (i64 r=p.eps;;r=std::min(limit,r+r/p.divisor)) {
            while (p.nodes[k].r < r) ++k;
            representative(r,p.nodes[k-1],p.nodes[k]);
            if (r==limit) break;
        }
        REQUIRE(minimum > 0 && peak >= 3*minimum);
        std::ostringstream out;
        out << p.header() << "CASH " << minimum << ' ' << maximum << ' ' << where << ' ' << peak
            << "\nSAMPLES " << stats.reps << ' ' << stats.cells << ' ' << stats.tickets << ' '
            << stats.runs << ' ' << stats.curves << '\n';
        left.output(out,minimum);
        right.output(out,minimum);
        return out.str();
    }
};

// The supplied grid is checked byte for byte against a fresh serialization,
// including every price, both endpoints, all cash and sample fields, and EOF.
void compare(const std::string &actual, const std::string &recorded) {
    if (actual == recorded) return;
    std::size_t at = 0;
    while (at < actual.size() && at < recorded.size() && actual[at]==recorded[at]) ++at;
    fail("grid mismatch at byte "+std::to_string(at)+", recomputed text begins "+
         actual.substr(at,60));
}
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc != 3 && argc != 4) fail("usage: grid_check PROFILE.txt OUTPUT.test [NEW-CURVES-FILE]");
        const Profile p(load_file(argv[1]));
        const auto recorded = load_file(argv[2]);
        REQUIRE(recorded.compare(0,p.header().size(),p.header()) == 0);
        Audit check(p);
        compare(check.run(),recorded);
        if (argc == 4) check.library.write_order(argv[3]);
        const auto &s = check.stats;
        std::cout << "{\"status\":\"pass\",\"lo\":" << p.x[0] << ",\"hi\":" << p.x[1]
                  << ",\"representatives\":" << s.reps << ",\"cells\":" << s.cells
                  << ",\"tickets\":" << s.tickets << ",\"curves\":" << s.curves
                  << ",\"runs\":" << s.runs << ",\"base_runs\":" << s.base_runs
                  << ",\"shifted_tickets\":" << s.shifted_tickets
                  << ",\"representative_bins\":" << s.rep_bins
                  << ",\"compared_prices\":" << 2*p.n << "}\n";
        return std::cout.good() ? 0 : 1;
    } catch (const std::exception &ex) {
        std::cerr << "grid_check: " << ex.what() << '\n';
        return 1;
    }
}
