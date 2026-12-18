import RP.Receipt.Grid
import RP.Receipt.Seek
namespace Rates
open Relay (Unit)
open Cells

def index : Bool → State → Tree
  | false,.openQ => singleOpenTree
  | false,.closed => singleClosedTree
  | false,.absent => singleAbsentTree
  | true,.openQ => highOpenTree
  | true,.closed => highClosedTree
  | true,.absent => highAbsentTree

theorem read_all (pr : Bool) (st : State) :
    Valid (index pr st) (topBox pr st) := by
  cases pr <;> cases st
  · exact singleOpenValid
  · exact singleClosedValid
  · exact singleAbsentValid
  · exact highOpenValid
  · exact highClosedValid
  exact highAbsentValid

def read (s f t : ℚ) (pr : Bool) (st : State) :=
  (index pr st).lookup s f t

theorem supply {s f t : ℚ} {pr : Bool} (st : State)
    (hs : 0 ≤ s) (hu : s ≤ J) (hf : Unit f) (ht : Unit t) (hp : pr=false → f=1) :
    (point s f pr st).applies t (read s f t pr st).2 (read s f t pr st).1 := by
  have hb : (topBox pr st).inBox s f := by
    refine ⟨hs,hu,?_,hf.le⟩
    change (if pr then (0:ℚ) else 1) ≤ f
    cases pr
    · exact (hp rfl).ge
    exact hf.nn
  exact Tree.found (read_all pr st).sound hb ht hf

def decay (x : ℚ) := min 1 (2/x-1)
def ratio (s e : ℚ) := e/(s-u s)

theorem decay_unit {x : ℚ} (hx : 0 < x) (hu : x ≤ 2) : Unit (decay x) := by
  refine ⟨le_min zero_le_one (sub_nonneg.mpr ?_),min_le_left ..⟩
  rwa [le_div_iff₀ hx,one_mul]

theorem decay_low {x : ℚ} (hx : 0 < x) (hu : x ≤ 1) : decay x=1 := by
  apply min_eq_left
  rw [le_sub_iff_add_le,le_div_iff₀ hx]
  linarith only [hu]

theorem ratio_spec {s e : ℚ} (he : 0 ≤ e) (hu : e ≤ s-u s) :
    Unit (ratio s e) ∧ ratio s e*(s-u s)=e := by
  unfold ratio
  rcases (he.trans hu).eq_or_lt with h|h
  · rw [← h]
    have hz := he.antisymm (hu.trans h.ge)
    rw [← hz]
    simp
    exact ⟨le_rfl,zero_le_one⟩
  exact ⟨⟨div_nonneg he h.le,(div_le_one h).mpr hu⟩,div_mul_cancel₀ _ h.ne'⟩

def win (s x : ℚ) (st : State) := point s (decay x) (decide (1<x)) st
def find (s x e : ℚ) (st : State) :=
  read s (decay x) (ratio s e) (decide (1<x)) st

theorem table {s x e : ℚ} (st : State) (hs : 0≤s) (hJ : s≤J)
    (hx : 0<x) (h₂ : x≤2) (he : 0≤e) (hu : e≤s-u s) :
    (win s x st).applies (ratio s e) (find s x e st).2 (find s x e st).1 := by
  exact supply st hs hJ (decay_unit hx h₂) (ratio_spec he hu).1
    (fun h => decay_low hx (le_of_not_gt (of_decide_eq_false h)))

theorem public_prices {s x e : ℚ} (st : State) (he : 0≤e) (hu : e≤s-u s) :
    (win s x st).D=(if st=.openQ then 0 else offer s) ∧
    (win s x st).money=(if 1<x then max 0 (s-p*decay x) else 0) ∧
    (win s x st).e (ratio s e)=
      (if st=.openQ then e else if st=.closed then s-u s else 0) ∧
    (win s x st).g (ratio s e)=(if st=.openQ then s-e else 0) ∧
    (win s x st).credit (ratio s e)=(if st=.openQ then s-e else offer s) := by
  have hh := (ratio_spec he hu).2
  have hg : (1-ratio s e)*s+ratio s e*u s=s-e := by linarith only [hh]
  cases st <;> simp [win,point,Window.D,Window.money,Window.e,Window.g,Window.credit,
    equal_floor,hh,hg]

end Rates
