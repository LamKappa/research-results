import RP.SF167.Reservoir
namespace R67.Closure
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {a : X → X → Prop} {w : X → ℚ}
variable {s : State X} {u v x y : X} {t n : ℕ}


variable {S : Finset X}
def worth (w : X → ℚ) (S : Finset X) := ∑ x ∈ S,w x
def account (s : State X) := ∑ x, max (s.2.2 x) 0
def crossing (s : State X) (S : Finset X) :=
  ∑ x∈S,∑ y ∈ Sᶜ,s.2.1 (x,y)

omit [DecidableEq X] in
theorem internal (h : Legal a w s) (S : Finset X) : (∑ x∈S,∑ y∈S,s.2.1 (x,y))=0 := by
  have he : (∑ x∈S,∑ y∈S,s.2.1 (x,y)) = ∑ x∈S,∑ y∈S,-s.2.1 (y,x) :=
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => h.skew x y
  simp only [sum_neg_distrib] at he
  conv_rhs at he => rw [sum_comm]
  linarith only [he]

theorem identity (h : Legal a w s) (S : Finset X) :
    worth w S=worth s.2.2 S+crossing s S := by
  unfold worth crossing
  simp only [h.excess,sum_sub_distrib]
  conv_rhs =>
    lhs
    rhs
    arg 2
    ext x
    rw [←sum_add_sum_compl S]
  rw [sum_add_distrib,internal h,zero_add,sub_add_cancel]

theorem across (h : Legal a w s) (hc : Closed a S) :
    crossing s S≤0 ∧ (crossing s S=0 ↔ Closed (stepTo a s) S) := by
  have hx (x) (hs : x∈S) (y) (ht : y ∈ Sᶜ) : s.2.1 (x,y) ≤ 0 :=
    h.cap _ _ (fun he => (mem_compl.mp ht) (hc x hs y he))
  have hh (x) (hs : x∈S) := sum_nonpos (hx x hs)
  unfold crossing
  rw [sum_eq_zero_iff_of_nonpos hh]
  refine ⟨sum_nonpos hh,?_,?_⟩
  · intro he x hs y hy
    by_contra hn
    have hn' : y ∈ Sᶜ := mem_compl.mpr hn
    have hz := (sum_eq_zero_iff_of_nonpos (hx x hs)).mp (he x hs) y hn'
    exact (hy.resolve_left (fun h => hn (hc _ hs _ h))).ne hz
  intro hc' x hs
  exact sum_eq_zero fun y ht => le_antisymm (hx x hs y ht)
    (le_of_not_gt fun he => mem_compl.mp ht (hc' _ hs _ (Or.inr he)))

theorem positive_part (S : Finset X) :
    worth s.2.2 S ≤ account s ∧
      (worth s.2.2 S=account s ↔ startSet s ⊆ S ∧ ∀ x ∈ S,0≤s.2.2 x) := by
  have he : worth s.2.2 S=(∑ x,if x ∈ S then s.2.2 x else 0) := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,worth]
  have hh (x) (_ : x ∈ (univ : Finset X)) :
      (if x ∈ S then s.2.2 x else 0) ≤ max (s.2.2 x) 0 := by
    split
    · exact le_max_left ..
    exact le_max_right ..
  rw [he,account,sum_eq_sum_iff_of_le hh]
  refine ⟨sum_le_sum hh,?_,?_⟩
  · intro ht
    constructor
    · intro x hx
      by_contra hn
      have he := ht x (mem_univ _)
      rw [ite_eq_right hn] at he
      exact (positive_start.mp hx).not_ge ((le_max_left ..).trans_eq he.symm)
    intro x hx
    have he := ht x (mem_univ _)
    rw [ite_eq_left hx] at he
    exact (le_max_right ..).trans_eq he.symm
  rintro ⟨hy,hx⟩ x _
  split
  next hn => exact (max_eq_left (hx x hn)).symm
  next hn => exact (max_eq_right (le_of_not_gt fun hp => hn (hy (positive_start.mpr hp)))).symm

def Least (a : X → X → Prop) (w : X → ℚ) (S : Finset X) :=
    Closed a S ∧ ∀ U, Closed a U →
      worth w U ≤ worth w S ∧ (worth w S ≤ worth w U → S⊆U)

theorem least (h : Legal a w s) (ht : ∀ x,¬can s x) : Least a w (side a s) := by
  have ho := side_closed a s
  have hx := (across h ho).2.mpr (saturated _ _)
  have he : worth w (side a s)=account s := by
    rw [identity h,hx,add_zero]
    exact (positive_part _).2.mpr ⟨start_inside ..,fun _ hx => inside_positive h ht hx⟩
  refine ⟨ho,fun U hu => ?_⟩
  rw [he,identity h U]
  obtain ⟨h₁,h₂⟩ := across h hu
  obtain ⟨h₃,h₄⟩ := positive_part (s:=s) U
  exact ⟨by linarith,fun hs => closed_iter (h₂.mp (by linarith only [hs,h₃,h₁]))
    (h₄.mp (by linarith only [hs,h₃,h₁])).1 _⟩

def result [QCode X] (a : X → X → Prop) (w : X → ℚ) := side a (rest a w)
theorem exact [QCode X] (a : X → X → Prop) (w : X → ℚ) : Least a w (result a w) :=
  least (terminal a w).1 (terminal a w).2

end
end R67.Closure
