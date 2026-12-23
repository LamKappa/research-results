import Candidate.OfferRecord
import Candidate.LinkedDecision
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {l : Route.Bundle V} {req : V → Bool} {k : Route.Plan V}

variable {line : List V} {nn : 0 ≤ K}


def market (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (X : List V) (rack : V → Route.Tariff) : GroupData V :=
  let mass := face d pool se t
  ⟨(backbone d pool se t o).filter (fun x => decide (0 < mass x)),mass,balance X rack⟩

def register (l : Route.Bundle V) : TwoPrices V := ⟨quote1 l,quote2 l⟩

theorem market_valid (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (sub : X ⊆ backbone d pool se t o) (posted : Posted d pool se t o X r time rack)
    (unit : totalPrice d pool se t=1) :
    Bounds (market d pool se t o X rack) := by
  have good := face_nonneg all h.nd d se t
  refine ⟨good,?_,fun z => (balance_cap h all sub posted z).1,
    fun z => (balance_cap h all sub posted z).2⟩
  unfold market
  dsimp only
  rw [live_sum,full_faces h,unit]
  intro x _ off;have := good x;grind

theorem register_valid (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (nd : X.Nodup) (keys : (l.map Prod.fst).Perm X)
    (trusted : ∀ x ∈ X, (rack x).Trusted) (valid : Route.realized rack w l) :
    PriceCaps (market d pool se t o X rack) (register l) :=
  ⟨fun x => (entry_bounds nd keys trusted valid x).1,fun x => (entry_bounds nd keys trusted valid x).2.1,
    fun x => (entry_bounds nd keys trusted valid x).2.2⟩

theorem filtered_limit {A : Type} {f : A → Rat} {l : List A} (p : A → Bool)
    (nn : ∀ x, 0 ≤ f x) : sumOn (l.filter p) f ≤ sumOn l f := by
  rw [Join.sum_mask,Join.bill]
  apply sumOn_mono
  intro x _;unfold Join.chooseOn;split
  · exact Rat.le_refl
  · exact nn _

theorem register_total (h : Geometry d pool o se s t K) (sub : X ⊆ backbone d pool se t o)
    (nd : X.Nodup) (keys : (l.map Prod.fst).Perm X) (b : Bounds (market d pool se t o X rack))
    (cap : PriceCaps (market d pool se t o X rack) (register l)) :
    let u := market d pool se t o X rack
    total (vectorize u (quote1 l))=sumOn l Route.value1 ∧
    total (vectorize u (quote2 l)) ≤ sumOn l Route.value2 := by
  dsimp only
  rw [group_total _ b,group_total _ b,
    ←entry_bill nd keys Route.value1,←entry_bill nd keys Route.value2]
  have e1 : sumOn (backbone d pool se t o) (quote1 l) = sumOn X (quote1 l) :=
    compact_sum nd (h.nd.filter _) sub (fun _ m => (missing_quota keys m).1)
  have e2 : sumOn (backbone d pool se t o) (quote2 l) = sumOn X (quote2 l) :=
    compact_sum nd (h.nd.filter _) sub (fun _ m => (missing_quota keys m).2)
  constructor
  · refine Eq.trans (live_sum ?_) e1
    intro x _ off
    have pos : 0 ≤ quote1 l x := cap.old_nonneg x
    have temp : quote1 l x ≤ 2*balance X rack x/3 := cap.cap x
    have v : balance X rack x ≤ 3/2*face d pool se t x := b.shortened x
    grind
  · refine Rat.le_trans (filtered_limit _ (f:=quote2 l) cap.held_nonneg) (show sumOn (backbone d pool se t o) (quote2 l) ≤ sumOn X (quote2 l) by rw [e2];exact Rat.le_refl)

end OnlineRTSP.Geo
