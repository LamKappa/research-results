import RP.SF165.Stop.Winners

/-! The original first two never fall into third place upon taking a
sublist. A paid child head is excluded even if it was a former tail. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

namespace Preference
variable {f : Preference V}

def afterTwo (f : Preference V) (S : Finset V) :=
  S.filter fun v => ∃ x ∈ S, ∃ y ∈ S,
    x ≠ y ∧ f.key v < f.key x ∧ f.key v < f.key y

theorem after_sub (f : Preference V) (S : Finset V) : f.afterTwo S ⊆ S := filter_subset _ _

theorem outer (hs : S ⊆ A) : f.afterTwo S ⊆ f.afterTwo A := by
  intro v hv
  obtain ⟨hv',u,hu,w,hw,hh,h₁,h₂⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hs hv',u,hs hu,w,hs hw,hh,h₁,h₂⟩

theorem best.outside (h : f.best A x) : x ∉ f.afterTwo A := by
  intro hx
  obtain ⟨_,u,hu,_,_,_,hh,_⟩ := mem_filter.mp hx
  exact hh.not_ge (h.2 _ hu)

omit [DecidableEq V] in
theorem best.unique (h : f.best A x) (h' : f.best A y) : x=y :=
  f.injective (le_antisymm (h'.2 _ h.1) (h.2 _ h'.1))

omit [DecidableEq V] in
theorem best.strict (h : f.best A x) (hv : v ∈ A) (hn : v ≠ x) :
    f.key v < f.key x :=
  lt_of_le_of_ne (h.2 _ hv) (fun he => hn (f.injective he))

theorem after_two (hx : f.best A x) (hy : f.best (A.erase x) y) :
    f.afterTwo A = (A.erase x).erase y := by
  ext v
  constructor
  · intro hv
    have hv' := f.after_sub A hv
    have hnx : v ≠ x := fun he => hx.outside (he ▸ hv)
    have hny : v ≠ y := by
      intro he
      subst v
      obtain ⟨_,u,hu,w,hw,huw,h₁,h₂⟩ := mem_filter.mp hv
      by_cases h : u = x
      · exact h₂.not_ge (hy.2 _ (mem_erase.mpr ⟨fun he' => huw (h.trans he'.symm),hw⟩))
      exact h₁.not_ge (hy.2 _ (mem_erase.mpr ⟨h,hu⟩))
    exact mem_erase.mpr ⟨hny,mem_erase.mpr ⟨hnx,hv'⟩⟩
  intro hv
  obtain ⟨hvy,hv'⟩ := mem_erase.mp hv
  obtain ⟨hvx,hvA⟩ := mem_erase.mp hv'
  obtain ⟨hyx,hyA⟩ := mem_erase.mp hy.1
  exact mem_filter.mpr ⟨hvA,x,hx.1,y,hyA,hyx.symm,hx.strict hvA hvx,hy.strict hv' hvy⟩

variable [QCode V]
def firstTwo (p : V → ℚ) (x y : V) :=
  by_prize p (fun v => if v=x then 2 else if v=y then 1 else 0)

theorem first_order (p : V → ℚ) (x y : V) (A : Finset V) :
    (firstTwo p x y).ordered p A := by_prize_valid _ _ _

theorem first_best (hx : x ∈ A) (hp : ∀ v ∈ A, p v ≤ p x) (y : V) :
    (firstTwo p x y).best A x := by
  unfold firstTwo
  apply by_prize_best hx hp
  intro v _ hv
  simp [hv]
  split <;> decide

theorem second_best (hy : y ∈ A.erase x) (hp : ∀ v ∈ A.erase x, p v ≤ p y) :
    (firstTwo p x y).best (A.erase x) y := by
  unfold firstTwo
  apply by_prize_best hy hp
  intro v hv hne
  simp [(mem_erase.mp hy).1,(mem_erase.mp hv).1,hne]

end Preference

end
end R65.Stop.Cut
