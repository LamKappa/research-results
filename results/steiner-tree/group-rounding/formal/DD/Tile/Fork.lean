import DD.Tile.Signals
import DD.Tile.Atoms
/-! Signed description of a nominal fork. The geometric guards in this file
are evaluated on ordinary real lengths in the interface theorems. -/
namespace DD.Tile.Signal
open Term Page Kind

def pos (i : ℕ) (b lim : Term) := cap (atom i) 0 b lim
def small (i : ℕ) (a b : Term) := lowerOf (atom i) a b ++ facts [atom i]
def first (a : Job) : Pane := ⟨a.panel,48⟩
def next (a : Job) : Pane := ⟨a.subpanel,78⟩
def leftP : Pane := ⟨6,78⟩
def rightP : Pane := ⟨6,85⟩

def rise (a : Job) : Term := Job.loEdge a.digit • r
def limit (a : Job) : Term := Job.loEdge (a.digit+1) • r
def bottom (a : Job) := low a.panel • t
def ceiling (a : Job) := roof a.panel • t

def bounds (a : Job) :=
  facts [q - bottom a,ceiling a - q] ++ put (!a.lo) (both q)

-- 11,12 stand for min(z,v) and min(z,u), respectively.
def narrow (a : Job) : Page :=
  put (a.ty == N && a.j == C) (small 11 z v) ++
  put (a.ty == N && a.i == C) (small 12 z u) ++
  put a.hi (
    pos 16 (rise a - A) x ++ pos 17 (V - limit a) x ++
    put (a.i == C || a.j == C) (pos 13 (u-z) u) ++
    put (a.i == C) (pos 14 (v-z) v ++ small 18 (rise a) (atom 13) ++
      pos 20 (atom 18-atom 14) x) ++
    put (a.j == C) (pos 15 (v₀-z) x ++ small 19 (rise a) (atom 15) ++
      pos 21 (atom 19-atom 13) x))

def stem (a : Job) : Page := baseRows ++ bounds a ++ narrow a ++ (first a).claims t r q

def basic (a : Job) : Term :=
  before a.toRole - (first a).fare a.key +
    (if a.hi then (9/100:ℚ) • atom 16 + cE • atom 17 +
      (if a.i == C then (1/10:ℚ) • atom 20 else 0) +
      (if a.j == C then (1/10:ℚ) • atom 21 else 0) else 0)

def cherryP (t r : Term) := cm • (t+r) + cC • (t-r)
def discount (a : Job) : Term := if a.pays then press else 0
def give (a : Job) : Term := (-(23/2000:ℚ)) • atom 22 + (1/3:ℚ) • discount a
def take (a : Job) : Term := (-(23/4000:ℚ)) • r + discount a

def unaryRows (a : Job) : Page :=
  both u ++ both (k-v₀) ++ both (V-A) ++ both o ++
  facts [(10:ℚ) • x - (3:ℚ) • y] ++
  put a.wide (facts [(8:ℚ) • W - (5:ℚ) • x]) ++
  put a.mid (facts [(5:ℚ) • W - (2:ℚ) • x,(5:ℚ) • x - (8:ℚ) • W]) ++
  put a.spare (facts [(2:ℚ) • x - (5:ℚ) • W]) ++
  put a.shut (facts [-g] ++ put (a.j == C) (facts [(10:ℚ) • W-x])) ++
  put a.third (small 22 ((1/2:ℚ) • r) A ++
    facts [atom 43 + (23/4000:ℚ) • r] ++
    either [one (atom 43 - give a), (-g,atom 43 - take a)])

def go (a : Job) : Term := if a.j == C then atom 24 else atom 23
def stop (a : Job) : Term :=
  if a.j == C && !a.wide && !a.mid then atom 24 else atom 23
def lowFine (a : Job) : Term :=
  (3/4:ℚ) • ((2:ℚ) • z-g-q) + if a.j == Z then 0 else (1/2:ℚ) • v + (1/4:ℚ) • g

def unaryAngles (a : Job) : Page :=
  put (a.relay || a.hi) (pos 23 (x-W) x ++ put (a.j == C) (cap (atom 24) (atom 23) v₀ x)) ++
  put a.hi (small 25 ((13/20:ℚ) • r) (go a)) ++
  pos 26 (g-(2:ℚ) • z+q) y ++ small 27 x (atom 26) ++
  put (a.ty == Z) (pos 28 (lowFine a) ((3:ℚ) • y))

def spreadFlag (a : Job) := a.lo && (a.quota == 2) && a.j == Z
def moneyFlag (a : Job) := a.lo && (a.quota == 2) && a.j == C
def specialRows (a : Job) : Page :=
  put (spreadFlag a) (
    cap (atom 29) (x-(2:ℚ) • z) ((2:ℚ) • z-x)
      ((first a).mult (fun b => |(3*b.1-1)/2|)) ++
    cap (atom 30) (g-z) (z-g) y ++ cap (atom 31) (v-z) (z-v) y ++
    cap (atom 32) (q-z) (z-q) ((first a).mult (fun b => |b.2-(1-b.1)/2|)))

def near (a : Job) := t - ceiling a
def far (a : Job) := t - bottom a
def incomeRows (a : Job) :=
  put (moneyFlag a) (
    small 33 x H ++
    cap (atom 34) (near a) (atom 33) t ++ pos 35 (atom 34 - z) t ++ small 36 (near a) (atom 35) ++
    cap (atom 37) (far a) (atom 33) t ++ pos 38 (atom 37 - z) t ++ small 39 (far a) (atom 38) ++
    pos 40 (near a - z) t ++ pos 41 (far a - z) t ++
    small 42 (atom 36-atom 40) (atom 39-atom 41) ++ pos 44 (atom 36-W) t)

def subRows (a : Job) :=
  put (a.j != C) (
    (next a).claims y v (if a.j == Z then g else 0) ++
    put (a.j == Z) (facts [g - low a.subpanel • y, roof a.subpanel • y - g]) ++
    put (a.j == N && a.ty == N) (facts [z - Job.loEdge a.way • v] ++
      put (a.way != 3) (facts [Job.loEdge (a.way+1) • v - z])))

def unary (a : Job) : Page :=
  stem a ++ unaryRows a ++ unaryAngles a ++ specialRows a ++ incomeRows a ++ subRows a

def spread (a : Job) : Term := if spreadFlag a then
  (1/3:ℚ) • (atom 29+atom 30+atom 31+atom 32) else y

def singleCost (a : Job) :=
  basic a + cm • x +
  (if a.ty == Z then (cd + (if a.j == C then ce else 0)) • H - cd3 • atom 28 else
    if a.j == C then (9/100:ℚ) • atom 11 + (19/1000:ℚ) • v else 0) +
  (if a.third then atom 43 else 0) +
  (if a.hi then ce • atom 25 else 0) +
  (if a.relay then ((ce+if a.j == C then ce3 else 0)*a.share) • stop a else 0) +
  (if moneyFlag a then ce • atom 42 + ce3 • atom 44 else 0) +
  (if a.j == C then cherryP y v else (next a).fare a.child) +
  (if a.lo then (45/1000:ℚ) else 40/1000) • atom 27 - cF • spread a

end DD.Tile.Signal
