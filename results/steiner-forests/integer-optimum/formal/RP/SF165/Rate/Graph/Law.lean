import RP.SF167.Fair

/-! Finite rational convex combinations used as comparison witnesses.
They do not replace any public procedure by a random algorithm. -/
namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical

structure Law (X : Type) where
  Ω : Type
  finite : Fintype Ω
  mass : @Mass Ω finite
  out : Ω → X

attribute [instance] Law.finite

namespace Law
variable {X Y : Type} (p : Law X)
def avg (f : X → ℚ) := p.mass.avg (fun i => f (p.out i))
def Supports (U : X → Prop) := ∀ i, 0 < p.mass.w i → U (p.out i)

theorem const (x : ℚ) : p.avg (fun _ => x) = x := p.mass.const _
theorem add (f g : X → ℚ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := p.mass.add _ _
theorem sub (f g : X → ℚ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := p.mass.sub _ _
theorem scale (t : ℚ) (f : X → ℚ) :
    p.avg (fun x => t * f x) = t * p.avg f := p.mass.scale _ _
theorem sums {I : Type} (S : Finset I) (f : X → I → ℚ) :
    p.avg (fun x => ∑ i ∈ S, f x i) = ∑ i ∈ S, p.avg (fun x => f x i) :=
  p.mass.sums S (fun j => f (p.out j))
theorem mono {f g : X → ℚ} (h : p.Supports (fun x => f x ≤ g x)) :
    p.avg f ≤ p.avg g := by
  apply sum_le_sum
  intro i _
  rcases (p.mass.nn i).eq_or_lt with he|he
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h i he) he.le

theorem congr {f g : X → ℚ} (h : p.Supports (fun x => f x = g x)) :
    p.avg f = p.avg g :=
  le_antisymm (p.mono fun i hi => (h i hi).le) (p.mono fun i hi => (h i hi).ge)

theorem pick (f : X → ℚ) : ∃ i, 0 < p.mass.w i ∧ f (p.out i) ≤ p.avg f :=
  p.mass.pick _

def point (x : X) : Law X :=
  ⟨Unit,inferInstance,⟨fun _ => 1,fun _ => le_rfl.trans zero_le_one,by simp⟩,fun _ => x⟩

@[simp] theorem point_avg (x : X) (f : X → ℚ) : (point x).avg f = f x := by
  exact (point x).const (f x)
theorem point_support {x : X} {P : X → Prop} (hx : P x) : (point x).Supports P := fun _ _ => hx

def map (f : X → Y) : Law Y := ⟨p.Ω,p.finite,p.mass,f ∘ p.out⟩
theorem map_avg (f : X → Y) (g : Y → ℚ) :
    (p.map f).avg g = p.avg (fun x => g (f x)) := rfl

variable (q : Law X) (t : ℚ)
def mix (ht : 0 ≤ t) (hu : t ≤ 1) : Law X where
  Ω := Sum p.Ω q.Ω
  finite := inferInstance
  mass := {
    w := Sum.elim (fun i => t * p.mass.w i) (fun j => (1-t) * q.mass.w j)
    nn := by
      rintro (i|j)
      · exact mul_nonneg ht (p.mass.nn _)
      exact mul_nonneg (sub_nonneg.mpr hu) (q.mass.nn _)
    total := by simp [Fintype.sum_sum_type,← mul_sum,p.mass.total,q.mass.total] }
  out := Sum.elim p.out q.out

theorem mix_avg (ht : 0 ≤ t) (hu : t ≤ 1) (f : X → ℚ) :
    (p.mix q t ht hu).avg f = t*p.avg f+(1-t)*q.avg f := by
  change (∑ i : Sum p.Ω q.Ω, Sum.elim (fun i => t * p.mass.w i)
    (fun j => (1-t) * q.mass.w j) i * f (Sum.elim p.out q.out i)) = _
  rw [Fintype.sum_sum_type]
  simp [avg,Mass.avg,mul_assoc,mul_sum]

theorem mix_support (ht : 0 ≤ t) (hu : t ≤ 1) {P : X → Prop}
    (hp : p.Supports P) (hq : q.Supports P) :
    (p.mix q t ht hu).Supports P := by
  rintro (i|j) he
  · apply hp i
    exact lt_of_le_of_ne (p.mass.nn _) (fun h => by
      change 0 < t * p.mass.w i at he; simp [← h] at he)
  apply hq j
  exact lt_of_le_of_ne (q.mass.nn _) (fun h => by
    change 0 < (1-t) * q.mass.w j at he; simp [← h] at he)

theorem pins (f : X → ℚ) (h : p.Supports (fun x => 1 ≤ f x)) (hu : p.avg f ≤ 1) :
    p.Supports (fun x => f x = 1) := by
  intro i hi
  apply le_antisymm _ (h i hi)
  by_contra! hh
  have h1 : p.avg (fun _ => 1) < p.avg f := by
    apply sum_lt_sum
    · intro j _
      rcases (p.mass.nn j).eq_or_lt with h0|h0
      · simp [← h0]
      exact mul_le_mul_of_nonneg_left (h j h0) h0.le
    exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left hh hi⟩
  rw [p.const] at h1
  exact hu.not_gt h1

end Law
end
end R65.Rate.Graph
