import Candidate.SourcePart
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable [DecidableEq V] {q : Rat}

def freeArcs (vs : List V) (w : Edge V → Rat) := (complete vs).filter fun e => decide (w e=0)
def debt (vs : List V) (w : Edge V → Rat) := ((complete vs).filter fun e => decide (w e≠0)).length
def Nonnegative (vs : List V) (w : Edge V → Rat) := ∀ e, Within vs e → 0 ≤ w e
def cuts (vs u : List V) := (complete vs).filter (entering u)
def token (vs u : List V) (o : V) (w : Edge V → Rat) := Geo.least w (o,o) (cuts vs u)
def price (vs u : List V) (o : V) (w : Edge V → Rat) := w (token vs u o w)
def deduct (w : Edge V → Rat) (u : List V) (q : Rat) (e : Edge V) :=
  if entering u e then w e-q else w e

omit [DecidableEq V] in
theorem free_iff : e ∈ freeArcs vs w ↔ Within vs e ∧ w e=0 := by simp [freeArcs,in_complete]

omit [DecidableEq V] in
theorem free_local (vs : List V) (w : Edge V → Rat) : Local vs (freeArcs vs w) :=
  fun _ m => (free_iff.mp m).1

theorem cut_iff : e ∈ cuts vs u ↔ Within vs e ∧ entering u e=true := by simp [cuts,in_complete]

structure Opened (vs roots u : List V) (w : Edge V → Rat) (q : Rat) : Prop where
  src : SourcePart vs (freeArcs vs w) roots u
  pos : 0<q
  bound : ∀ e ∈ cuts vs u, q ≤ w e
  exactFee : ∃ e ∈ cuts vs u, w e=q

theorem fee (loc : roots ⊆ vs) (source : o ∈ roots) (cost : Nonnegative vs w)
    (h : SourcePart vs (freeArcs vs w) roots u) :
    Opened vs roots u w (price vs u o w) := by
  obtain ⟨x,hit⟩ := h.hits
  have inCut : (o,x) ∈ cuts vs u :=
    cut_iff.mpr ⟨⟨loc source,h.inside hit⟩,enters.mpr ⟨fun m => h.fresh _ m source,hit⟩⟩
  have chosen : token vs u o w ∈ cuts vs u := by
    apply Geo.least_mem
    cases e : cuts vs u with
    | nil => rw [e] at inCut;contradiction
    | cons => rfl
  obtain ⟨inside,p⟩ := cut_iff.mp chosen
  refine ⟨h,?_,fun _ m => Geo.least_le _ _ m,_,chosen,rfl⟩
  have nn := cost _ inside
  have diff : w (token vs u o w)≠0 := by
    intro eq
    have := h.sealed _ (free_iff.mpr ⟨inside,eq⟩);grind
  unfold price;grind

theorem Opened.lower (h : Opened vs roots u w q) (cost : Nonnegative vs w)
    (e : Edge V) (m : Within vs e) : 0 ≤ deduct w u q e ∧ deduct w u q e ≤ w e := by
  have := h.pos;have := cost e m
  unfold deduct;split
  · have := h.bound e (cut_iff.mpr ⟨m,by assumption⟩);grind
  · grind

theorem Opened.reduce (h : Opened vs roots u w q) (cost : Nonnegative vs w) :
    Nonnegative vs (deduct w u q) := fun _ m => (h.lower cost _ m).1

theorem Opened.progress (h : Opened vs roots u w q) (cost : Nonnegative vs w) :
    debt vs (deduct w u q)<debt vs w := by
  obtain ⟨e,m,eq⟩ := h.exactFee
  obtain ⟨i,a⟩ := cut_iff.mp m
  unfold debt
  refine Join.strict_progress _ _ ?_ (in_complete.mpr i) ?_ ?_
  · intro z k r
    have := h.lower cost _ (in_complete.mp k)
    simp only [decide_eq_true_eq] at r ⊢;grind
  · have := h.pos;exact decide_eq_true (by grind)
  · simp [deduct,a,eq,Rat.sub_self]

end OnlineRTSP.Branch
