import Word3.DualRows
import Word3.AllReads

/-! Logical key of a physical insertion. All translations act on the
input in the original coordinates, before the compact frequency map. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Panel
open Stream.Rates ReadTable Orbit Probe Probe.Axes

variable {p m k v e d j : ℕ} [Fact p.Prime]

abbrev Atom (p m k v d e : ℕ) :=
  Entry (Direct p d) (Axes.Full p (25*m) (k*v)) (BandAll p (25*m) (k*v)) (Tail p e)
abbrev Delta (p m k v : ℕ) := flat k v → Wiring.Request p (25*m)

def lhs (r : Delta p m k v) (y : Atom p m k v d e) : LeftKey p m k v e :=
  let f := y.1.2 - Post.source r
  ((fun i => (f i).1),(fun i => (f i).2),y.2.1 - Post.low r,y.2.2)

def rhs (r : Delta p m k v) (g : Direct p d) (hj : j ≤ ell p d)
    (y : Atom p m k v d e) : UnshiftedKey p m k v e (Binary j) :=
  (-y.1.2 - Post.second r,top g hj y.1.1,y.2.1,y.2.2)

theorem uncouple {I H A : Type} (f : I → H × A) (h : I → H) (a : I → A) :
    ((fun i => (f i).1) = h ∧ (fun i => (f i).2) = a) ↔ f = (fun i => (h i,a i)) := by
  constructor
  · rintro ⟨rfl,rfl⟩;rfl
  · rintro rfl;exact ⟨rfl,rfl⟩

theorem lhs_iff (r : Delta p m k v) (y : Atom p m k v d e) (h a b w) :
    lhs r y = (h,a,b,w) ↔
      y.1.2 = (fun i => (h i,a i))+Post.source r ∧ y.2.1 = b+Post.low r ∧ y.2.2 = w := by
  simp only [lhs,Prod.mk.injEq,←and_assoc]
  rw [uncouple,sub_eq_iff_eq_add,sub_eq_iff_eq_add]

theorem rhs_iff (r : Delta p m k v) (g : Direct p d) (hj : j ≤ ell p d)
    (y : Atom p m k v d e) (l t b w) :
    rhs r g hj y = (l,t,b,w) ↔
      y.1.2 = -(l+Post.second r) ∧ top g hj y.1.1 = t ∧ y.2.1 = b ∧ y.2.2 = w := by
  simp only [rhs,Prod.mk.injEq,sub_eq_iff_eq_add,neg_eq_iff_eq_neg]

end Word3.Panel
