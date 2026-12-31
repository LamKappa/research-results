import RP.SF167.LinearRead
namespace R67.Readout
open Finset Port
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {i j h : Mask D}
    {R : Finset D} {A : Finset (Mask D)} {f : Mask D → D}


def portion (A : Finset (Mask D)) (name : Mask D → D) := ∑ i ∈ A,unitName (name i)

theorem first_hit (hi : i ∈ A) (hp : i (f i) ≠ 0)
    (hn : ∀ j ∈ A,j≠i → i (f j)=0) :
    pair i (portion A f)=1 := by
  rw [portion,several,sum_eq_single_of_mem _ hi,at_name]
  · exact (bit_cases _).resolve_left hp
  intro j hj he
  rw [at_name,hn j hj he]

theorem portion_absent (h₀ : ∀ j ∈ A, i (f j) = 0) :
    pair i (portion A f) = 0 := by
  rw [portion,several]
  exact sum_eq_zero fun _ h => (at_name ..).trans (h₀ _ h)

theorem radical (u : Mask D)
    (hf : ∀ j ∈ A,f j ∈ R) (hz : ∀ d ∈ R,i d = 0)
    (b : Mask D) : pair i (choose R A f b u) = pair i b := by
  have hh : pair i (Guard.clip R u) = 0 := by
    apply sum_eq_zero
    intro d _
    by_cases hd : d ∈ R
    · rw [hz _ hd,zero_mul]
    simp [Guard.clip,hd]
  rw [choose,patch,additive,several,additive i b,hh,add_zero]
  rw [sum_eq_zero,add_zero]
  intro j hj
  rw [scaled,hz _ (hf _ hj),mul_zero]

theorem supported (hf : ∀ j ∈ A, f j ∈ R) (u : Mask D)
    {S : Finset (Mask D)} {name : Mask D → D}
    (hn : pair i (choose R A f (portion S name) u) ≠ 0) :
    (∃ d ∈ R, i d ≠ 0) ∨ ∃ j ∈ S, i (name j) ≠ 0 := by
  by_contra! h
  exact hn ((radical u hf h.1 _).trans (portion_absent h.2))

omit [Fintype D] [DecidableEq D] in
theorem probe {K : Finset (Mask D)} (hK : Resolves R K) (hi : i∈K) (hh : h∈K)
    (hn : i≠0) (ht : i≠h) (d : D) :
    ∃ z ∈ R,i z ≠ h z*i d := by
  by_contra! he
  rcases bit_cases (i d) with hv|hv
  · apply hn
    refine hK i (row_mem id hi) ?_
    intro z hz
    rw [he z hz,hv,mul_zero]
  apply ht
  apply sub_eq_zero.mp
  refine hK _ (Submodule.sub_mem _ (row_mem id hi) (row_mem id hh)) ?_
  intro z hz
  rw [Pi.sub_apply,he z hz,hv,mul_one,sub_self]

end
end R67.Readout
