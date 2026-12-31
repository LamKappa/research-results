import RP.SF167.WideDensity
import RP.SF167.OldCuts
namespace R67.Wide
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {I O K R M N : Type} [DecidableEq I] [DecidableEq K]
    [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
    [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]
    {v : I → M} {col : I → K} {A Z : Finset I} {D T B : Finset R}
    {part : R → Finset I} {lo : R → I}
    {w : I → ℚ} {m y : R → ℚ} [LinearOrder O] {ord : I → O}

namespace Data
variable (ha : Data v col A Z D part lo ord)
    {i j : R}
include ha

omit [FiniteDimensional Bit M] in
omit [DecidableEq I] in
theorem one_piece (hi : i ∈ D) {z : I} (hz : z ∈ part i)
    {L : M →ₗ[Bit] M} (hL : ∀ t ∈ A,L (v t) = if col t=col z then v t else 0) :
    L (whole v part i) = v z := by
  rw [whole,map_sum,sum_eq_single z]
  · rw [hL _ (ha.roots _ hi hz),ite_eq_left rfl]
  · intro t ht hne
    rw [hL t (ha.roots i hi ht),ite_eq_right (fun he => hne (ha.uniq _ hi ht hz he))]
  · exact fun h => (h hz).elim

omit [FiniteDimensional Bit M] in
omit [DecidableEq I] in
theorem row_ne (hi : i ∈ D) : whole v part i ≠ 0 := by
  obtain ⟨L,hL⟩ := ha.project (col (lo i))
  have h := ha.one_piece hi (ha.first _ hi) hL
  intro he
  rw [he,map_zero] at h
  exact ha.live _ (ha.roots _ hi (ha.first i hi)) h.symm

omit [FiniteDimensional Bit M] in
omit [DecidableEq I] in
theorem same_parts (hi : i ∈ D) (hj : j ∈ D)
    (hin : Set.InjOn v A) (he : whole v part i=whole v part j) :
    part i ⊆ part j := by
  intro z hz
  obtain ⟨L,hL⟩ := ha.project (col z)
  have h := ha.one_piece hi hz hL
  rw [he] at h
  by_cases hx : ∃ t ∈ part j,col t = col z
  · obtain ⟨t,ht,hz'⟩ := hx
    have hL' : ∀ u ∈ A,L (v u)=if col u=col t then v u else 0 := by rw [hz'];exact hL
    have heq := (ha.one_piece hj ht hL').symm.trans h
    have et := hin (ha.roots _ hj ht) (ha.roots _ hi hz) heq
    exact et ▸ ht
  have h0 : L (whole v part j)=0 := by
    rw [whole,map_sum]
    exact sum_eq_zero fun t ht =>
      (hL t (ha.roots _ hj ht)).trans (ite_eq_right (fun ht' => hx ⟨t,ht,ht'⟩))
  exact (ha.live _ (ha.roots _ hi hz) (h.symm.trans h0)).elim

omit [FiniteDimensional Bit M] in
theorem same_charge (hi : i ∈ D) (hj : j ∈ D) (hin : Set.InjOn v A)
    (he : whole v part i=whole v part j) : lo i=lo j := by
  by_contra hn
  have h1 := ha.same_parts hi hj hin he (ha.first _ hi)
  have h2 := ha.same_parts hj hi hin he.symm (ha.first _ hj)
  exact (ha.ordered _ hi _ h2 (Ne.symm hn)).not_ge (ha.ordered _ hj _ h1 hn).le

end Data

def Public (v : I → M) (D : Finset R) (part : R → Finset I) (lo : R → I) : Prop :=
  ∀ T ⊆ D,(T.image lo).card ≤ 3*dim (rows (whole v part) T)

variable {X E B' : Type} [Fintype B'] [DecidableEq X] [DecidableEq E] [Fintype X]
    {g : Net X E B'} {P : Finset E} {h : History E} {U : Submodule Bit (Mask B')}

theorem public_of_cuts {a : I → (Mask B' ⧸ U)}
    (ha : Data a col A Z D part lo ord) (hin : Set.InjOn a A) (he : Hierarchy.Exposed g P h U)
    (hw : ∀ i ∈ D,∃ j ∈ g.labels P h,U.mkQ j=whole a part i) :
    Public a D part lo := by
  intro T ht
  rcases T.eq_empty_or_nonempty with hx|hx
  · simp [hx]
  have hm (z : I) : ∃ i,z ∈ T.image lo → i ∈ T ∧ lo i=z := by
    by_cases hz : z ∈ T.image lo
    · obtain ⟨i,hi,he⟩ := mem_image.mp hz
      exact ⟨i,fun _ => ⟨hi,he⟩⟩
    exact ⟨hx.choose,fun h' => (hz h').elim⟩
  choose f hf using hm
  let u := fun z => whole a part (f z)
  have hh (z : I) (hz : z ∈ T.image lo) := ht (hf z hz).1
  have hn : Set.InjOn u (T.image lo) := by
    intro i hi j hj hij
    exact (hf i hi).2.symm.trans ((ha.same_charge (hh i hi) (hh j hj) hin hij).trans
      (hf j hj).2)
  have hc := Hierarchy.count he (T.image lo) u (fun z hz => hw _ (hh z hz))
    (fun z hz => ha.row_ne (hh z hz)) hn
  exact hc.trans (Nat.mul_le_mul_left _ (dim_mono (rows_le.mpr
    fun z hz => row_mem (whole a part) (hf z hz).1)))

end
end R67.Wide
