import RP.SF167.HighFromGraph
import RP.SF167.Dictionary
import RP.SF167.RealWide
import RP.SF167.Moments
/-! A positive interval keeps both real old blocks and the current
history of true comparison groups. Zero-length events are not rows. -/
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}


structure Era (V E : Type) where
  old : Finset E
  cmp : Finset (TrialID V E)
  names : Finset V
  start : ℚ
  len : ℚ
  pos : 0 < len

namespace Era

variable (r : Era V E)
def finish := r.start+r.len
def stamp (U : Finset V) : Stamp V := ⟨Net.tag U,r.start,r.len,r.pos⟩
def revenues (g : Net V E D) (r : Era V E) (f : Stamp V → ℚ) :=
  ∑ U ∈ g.active r.old, f (r.stamp U)
def groupCharge (g : Net V E D) (r : Era V E) :=
  2*r.len*(g.overlay.spread r.cmp r.names:ℚ)

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem positive : r.start < r.finish := lt_add_of_pos_right _ r.pos

def Before (r q : Era V E) :=
  r.finish ≤ q.start ∧ r.old ⊆ q.old ∧ r.cmp ⊆ q.cmp

def Sound (g : Net V E D) (r : Era V E) :=
  g.Leaders r.old r.names ∧ g.overlay.serves r.cmp ∧ g.protects r.old r.cmp

theorem batch_eq (g : Net V E D) (r : Era V E) (f : Stamp V → ℚ) :
    ((g.batch r.old r.start r.len).map f).sum = revenues g r f := by
  let _ := g.data.codeV
  rw [Net.batch,dite_eq_left r.pos,List.map_map,Net.list_total]
  rfl

end Era

structure Clock (g : Net V E D) (P : Finset E) (Z : Finset (TrialID V E))
    (h : History E) (s Y : ℚ) (T : Finset (Era V E)) : Prop where
  sound : ∀ r ∈ T, Era.Sound g r
  origin : ∀ r ∈ T, s ≤ r.start ∧ P ⊆ r.old ∧ Z ⊆ r.cmp
  ordered : ∀ r ∈ T, ∀ q ∈ T, r.finish ≤ q.finish → r=q ∨ r.Before q
  before : ∀ r ∈ T, h.before P s r.finish = r.old
  balance : ∀ r ∈ T, s + (∑ z ∈ T with z.finish ≤ r.finish, z.len) = r.finish
  account : ∀ f, ((g.records h P s).map f).sum = ∑ r ∈ T, Era.revenues g r f
  bill : (∑ r ∈ T, Era.groupCharge g r) = Y

namespace Clock
variable {r q z : Era V E} {T : Finset (Era V E)}
theorem nil (g : Net V E D) (P : Finset E) (Z : Finset (TrialID V E)) (s : ℚ) :
    Clock g P Z .done s 0 ∅ := by
  constructor <;> simp [Net.records]

theorem zero (ht : Clock g (insert i P) (Z ∪ L) h (s+0) Y T) :
    Clock g P Z (.tick i 0 h) s Y T := by
  rw [add_zero] at ht
  refine ⟨ht.sound,?_,ht.ordered,?_,ht.balance,?_,ht.bill⟩
  · intro r hr
    obtain ⟨h1,h2,h3⟩ := ht.origin r hr
    exact ⟨h1,(subset_insert _ _).trans h2,subset_union_left.trans h3⟩
  · intro r hr
    rw [History.before,add_zero,ite_eq_left ((ht.origin r hr).1.trans_lt r.positive)]
    exact ht.before r hr
  · intro f
    simp [Net.records,Net.batch,ht.account]
end Clock

end
end R67
