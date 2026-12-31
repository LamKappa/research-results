import RP.SF167.Trail
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}

variable {p : Tour V} {n : ℕ} {b₁ b₂ b₃ : Bool} {L : Finset V}
variable (hc : ActualClock g P F h Y T) (hp : traces g P F T p) (hn : n ≤ 3)


structure Guard (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (n : ℕ) where
  tie : Finset V → ℚ
  mark : ℚ → Finset V → Finset V → Prop
  due : ∀ ⦃t J K⦄,mark t J K → t ≤ age g P F T J ∧ (age g P F T J < age g P F T K ∨
     age g P F T J=age g P F T K ∧ tie J < tie K)
  unique : ∀ ⦃s t J K L⦄,mark s J K → mark t J L → K=L
  when : ∀ ⦃t J K⦄,mark t J K → ∃ r ∈ T,r.finish=t ∧
    (atMost g P F r J n → ∀ U ∈ traffic g P F r J,owners g P F (word g U)={J,K})
  later : ∀ ⦃t J K⦄,mark t J K → ∀ r ∈ T,t ≤ r.finish → atMost g P F r J n →
     ∀ U ∈ traffic g P F r J,K ∈ owners g P F (word g U)
  diff : ∀ ⦃t J K⦄,mark t J K → J≠K

def plain (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (n : ℕ) :
    Guard g P F T n where
  tie := fun _ => 0
  mark := fun _ _ _ => False
  due := by simp
  unique := by simp
  when := by simp
  later := by simp
  diff := by simp

variable (a : Guard g P F T n)
include hc hp hn

theorem together_at (h₁ : raw g P F T p n t J b₁ L b₃)
    (h₂ : t ≤ age g P F T J') (he : J≠J')
    (h : ∀ r ∈ T,r.finish=t → count g P F r J' ≤ n ∧
       post g r (p J b₁)=post g r (p J' b₂)) : J'=L := by
  obtain ⟨_,r,hr,rfl,_,_,U,_,hm,hx,_⟩ := h₁
  obtain ⟨h₃,h₄⟩ := h _ hr rfl
  have hf : atMost g P F r J' 3 := ⟨(age_test hc hr).mpr h₂,h₃.trans hn⟩
  have hu := ((hp J').1 r hr hf).1 b₂
  rw [←h₄,hx] at hu
  have hb := (mem_filter.mp hu).2
  rw [hm] at hb
  exact mem_singleton.mp ((mem_insert.mp hb).resolve_left (Ne.symm he))

theorem guard_at (a : Guard g P F T n)
    (ht : t ≤ age g P F T J') (he : J≠J') (hm : a.mark t J L)
    (h : ∀ r ∈ T,r.finish=t → count g P F r J ≤ n ∧ count g P F r J' ≤ n ∧
       post g r (p J b₁)=post g r (p J' b₂)) : J'=L := by
  obtain ⟨r,hr,rfl,h₁⟩ := a.when hm
  obtain ⟨h₂,h₃,h₄⟩ := h _ hr rfl
  have ha := (age_test hc hr).mpr (a.due hm).1
  have hb := (age_test hc hr).mpr ht
  have hu := ((hp J).1 r hr ⟨ha,h₂.trans hn⟩).1 b₁
  have hv := ((hp J').1 r hr ⟨hb,h₃.trans hn⟩).1 b₂
  have hp' := (mem_filter.mp hv).2
  rw [←h₄,h₁ ⟨ha,h₂⟩ _ hu] at hp'
  exact mem_singleton.mp ((mem_insert.mp hp').resolve_left (Ne.symm he))

omit hc in
theorem guard_after (a : Guard g P F T n) (hst : s ≤ t)
    (hm : a.mark s J L) (he : raw g P F T p n t J b₁ J' b₂) : J'=L := by
  obtain ⟨_,r,hr,rfl,ha,_,U,_,hg,hx,_⟩ := he
  have hu := ((hp J).1 r hr ⟨ha.1,ha.2.trans hn⟩).1 b₁
  rw [hx] at hu
  have hb := a.later hm r hr hst ha _ hu
  rw [hg] at hb
  exact (mem_singleton.mp ((mem_insert.mp hb).resolve_left (Ne.symm (a.diff hm)))).symm
end Tracks
end Season
end Era
end
end R67
