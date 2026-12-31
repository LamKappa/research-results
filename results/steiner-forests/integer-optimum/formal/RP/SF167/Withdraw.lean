import RP.SF167.Arrive
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {S : Finset X} {x y z w : X}
    {i j k l : Bool} {s t q r : ℚ}

namespace Diary
variable {a : Diary X} {M : Paired X}


omit [DecidableEq X] in
theorem Valid.sides (hv : a.Valid S s M)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (h₁ : M x i y j) (h₂ : M x k z l) {b c : Bool} (h₃ : M x b w c)
    (hn : y≠z) (hn' : y≠w) : z=w := by
  have h₄ : i ≠ k := by
    intro h; subst k;exact hn (hv.only hx hy hz h₁ h₂)
  have h₅ : i ≠ b := by
    intro h; subst b;exact hn' (hv.only hx hy hw h₁ h₃)
  have h₆ : k=b := by
    cases i <;> cases k <;> cases b <;> simp_all
  subst b
  exact hv.only hx hz hw h₂ h₃

theorem removed (hv : a.Valid S (a.age x) M) (hx : x ∈ S)
    (hmin : ∀ y ∈ S,¬a.ties y x) :
    a.Valid (S.erase x) (a.age x) (remove M x) := by
  constructor
  · intro y i z j hy hz he
    rcases he with he|he
    · exact hv.apart (mem_erase.mp hy).2 (mem_erase.mp hz).2 he
    exact he.1
  · intro y i z j hy hz he
    obtain ⟨_,hy⟩ := mem_erase.mp hy
    obtain ⟨_,hz⟩ := mem_erase.mp hz
    rcases he with he|⟨hn,k,l,h₁,h₂⟩
    · exact .inl (hv.swap hy hz he)
    exact .inr ⟨Ne.symm hn,l,k,hv.swap hx hz h₂,hv.swap hy hx h₁⟩
  · intro y i z j w k hy hz hw he he'
    obtain ⟨_,hy⟩ := mem_erase.mp hy
    obtain ⟨hz',hz⟩ := mem_erase.mp hz
    obtain ⟨hw',hw⟩ := mem_erase.mp hw
    rcases he with he|⟨hn,b,c,h₁,h₂⟩ <;> rcases he' with he'|⟨hn',p,q,h₃,h₄⟩
    · exact hv.only hy hz hw he he'
    · exact (hz' (hv.only hy hz hx he h₃)).elim
    · exact (hw' (hv.only hy hw hx he' h₁)).elim
    exact hv.sides hx hy hz hw (hv.swap hy hx h₁) h₂ h₄ hn hn'
  · intro y i z j hy hz he
    obtain ⟨_,hy⟩ := mem_erase.mp hy
    obtain ⟨_,hz⟩ := mem_erase.mp hz
    rcases he with he|⟨_,k,l,h₁,h₂⟩
    · exact hv.witnessed hy hz he
    exact a.join le_rfl (hv.witnessed hy hx h₁) (hv.witnessed hx hz h₂)
  intro y i z j t w hy hz he ht hm
  obtain ⟨_,hy⟩ := mem_erase.mp hy
  rcases he with he|⟨_,_,_,h₁,_⟩
  · exact hv.reserve hy (mem_erase.mp hz).2 he ht hm
  obtain rfl := hv.reserve hy hx h₁ ht hm
  exact (hmin y hy (a.due hm).2).elim
end Diary
end
end R67.Clusters
