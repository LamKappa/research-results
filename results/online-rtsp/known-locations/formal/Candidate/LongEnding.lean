import Candidate.FreshPrice
import Candidate.UnifiedTail
namespace OnlineRTSP.Geo
open Network Listing HeadRule Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}

def longClock : Rat := 29/50
def longCash : Rat := 21/50

def longResult (g : Enclose.Book) (d : Space V) (pool : List V)
    (se : List (Ball V)) (t : Stage V) (o : V) (line : List V) (J : Nat) (r : V → Rat) :=
  completeRun g d pool r o (longJobs d pool se t o line) o longClock longCash false J (longOptions o line)

theorem long_ledger (x : Rat) :
    3/2-longCash+Deterministic.ledger false (3/2) longCash x=254890774929/200000000000 := by
  rw [Deterministic.ledger,ite_eq_right (by decide +kernel),unitPrice,ite_eq_right (by decide),
    show clamp (longCash/(3/2))=28/100 by decide +kernel,curve_end.1]
  decide +kernel

theorem long_control {x e r D C S : Rat} (nn : 0≤C) (ss : 1+x≤staticAllowance*C)
    (big : 45/100≤x) (cost : e≤1000000000000000000*D) (ds : D≤tiny*C) :
    max (longClock+x+longCash) C+S+
      (3/2-longCash+Deterministic.ledger false (3/2) longCash r+(totalGap x C+x-S)+
       risk (quota (3/2) longCash)+e) ≤ 219/100*C := by
  have short : D≤C/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    rw [show tiny=1/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel] at ds
    grind
  rw [long_ledger]
  apply long_case (s:=S) (E:=254890774929/200000000000+(totalGap x C+x-S)+
    risk (quota (3/2) longCash)+e) (R:=0) nn ss short big
  · unfold longClock longCash baseGap;grind
  · rw [show risk (quota (3/2) longCash)=21/50000000000 by decide +kernel]
    unfold smallError;unfold staticAllowance at ss;grind

theorem Geometry.diameter_control (h : Geometry d pool o se s t K)
    (clock : Geo.Dated d r pool o C p) : diamSum d pool se t≤tiny*C := by
  have v := h.diameter _ _ clock.trip.1 clock.trip.2.1
  exact Rat.le_trans v (Rat.mul_le_mul_of_nonneg_left clock.length (Rat.le_of_lt tiny_pos))

theorem full_price_long (f : Enclose.ClosedBook g0) (h : Geometry d pool o se s t (2*sparseFactor J))
    (full : ∀ x,x∈pool) (strict : ∀ x y,d.d x y=0 → x=y)
    (clock : Geo.Dated d r pool o C p)
    (near : Near d (backbone d pool se t o) o line)
    (one : totalPrice d pool se t=1) (big : 45/100≤via d o o line) :
    let out := longResult g0 d pool se t o line J r
    Drive.Runs d r o 0 out.2 o out.1 ∧ (Drive.done out.2).Perm pool ∧ out.1≤219/100*C := by
  obtain ⟨proper,serve,size⟩ := h.long_support full near
  rw [one,Rat.mul_one] at size
  let jobs := longJobs d pool se t o line
  let pre := process g0 d pool r o jobs o longClock longCash false
  let score := via d o o (lastPrice d pool o jobs pre J (longOptions o line))
  let x := via d o o line
  have shorter : score≤x := h.short_last full near pre
  have positive := clock.nonneg
  have n : 0≤totalGap x C+x-score := by unfold totalGap baseGap slackCost;grind
  have lim : C-(longClock+longCash)+8*tau*C≤backCost 0 score+(totalGap x C+x-score) := by
    rw [show tau=1/100000000000000000000 by decide +kernel]
    unfold longClock longCash backCost totalGap baseGap slackCost;grind
  have u := faithful f strict proper h full clock
    (show d.d o o≤0 by rw [d.diag];exact Rat.le_refl) (by decide +kernel : 0≤longClock)
    false longCash (longOptions o line) n lim
  refine ⟨u.closes.starts (by decide +kernel : 0≤longClock),u.serves.trans serve,?_⟩
  have base := h.base full clock near one
  rw [show 1+6*tau=staticAllowance by decide +kernel] at base
  apply Rat.le_trans u.paid
  rw [footprint,long_length,priceBound,size]
  exact long_control positive base big (h.long_leak full near) (h.diameter_control clock)

end OnlineRTSP.Geo

