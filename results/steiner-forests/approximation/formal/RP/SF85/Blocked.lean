import RP.SF85.RowsEarly
namespace R85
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

variable [tune : Precision]
namespace Scene
variable (a : Scene g P F h Y T)

def failAt (J : Finset V) :=
  (g.labels P h).filter fun i => a.known i ∧
    ∃ j ∈ Parcel.rights g P h i,J ∈ owners g P F j ∧ ¬timely g P F T a.cap J j

def failures := (g.labels P h).filter (fun i => a.known i ∧ a.failure i)

theorem fail_at (J : Finset V) :
    ∑ i ∈ a.failAt J,g.publicTime P h i ≤ 4*periods*charge g P F T J (a.cap J) := by
  have he : ∀ i ∈ a.failAt J,∃ d ∈ a.pivot J,i d ≠ 0 := by
    intro i hi
    obtain ⟨_,hk,j,hj,h₁,_⟩ := mem_filter.mp hi
    exact a.pivots hk (ownership_sub hj h₁)
  have ht (r) (hr : r ∈ T) (U) (hu : U ∈ g.active r.old) (hi : word g U ∈ a.failAt J) :
      r.finish ≤ 2*periods*a.previous J := by
    obtain ⟨_,hk,j,hj,h₁,h₂⟩ := mem_filter.mp hi
    have hc := a.early_mass hk hj h₂ h₁
    obtain ⟨d,hd,_⟩ := owner_iff.mp h₁
    have hl := (wait_test a.clock hr).mp ((on_row hu).mp (Badge.wanted_sub hj d hd)).1
    rw [← use_name a.clock a.history] at hl
    exact hl.trans ((Net.after_user hd).trans hc)
  have hn := a.previous_nn J
  have hx := funded_prefix a.clock (by positivity) (filter_subset ..) he ht
  rw [←a.previous_sum]
  exact hx.trans (by
    have h1 : ((a.pivot J).card:ℚ) ≤ a.cap J := Nat.cast_le.mpr (a.basis J).length
    linarith only [mul_le_mul_of_nonneg_right h1
      (show 0 ≤ (4:ℚ)*periods*a.previous J by positivity)])

theorem fault_cover : a.failures ⊆ univ.biUnion a.failAt := by
  intro i hi
  obtain ⟨hi,hk,j,hj,hn⟩ := mem_filter.mp hi
  unfold known covers at hn
  push Not at hn
  obtain ⟨J,hJ,ht⟩ := hn
  exact mem_biUnion.mpr ⟨J,mem_univ _,mem_filter.mpr ⟨hi,hk,j,hj,hJ,ht⟩⟩

theorem only_once :
    (∑ i ∈ a.failures,g.publicTime P h i) ≤ 4*periods*tiny*g.bill F := by
  have hq (Q : Finset (Finset V)) :
      (∑ i ∈ Q.biUnion a.failAt,g.publicTime P h i) ≤
        ∑ J ∈ Q,∑ i ∈ a.failAt J,g.publicTime P h i := by
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert J Q hj ih =>
      rw [biUnion_insert,sum_insert hj]
      exact le_trans (le_add_of_nonneg_right (sum_nonneg
        (f:=g.publicTime P h) (s:=a.failAt J ∩ Q.biUnion a.failAt)
          fun _ _ => g.public_nn ..)) (sum_union_inter.trans_le (add_le_add le_rfl ih))
  have ht := (hq univ).trans (sum_le_sum fun J _ => a.fail_at J)
  rw [←mul_sum] at ht
  refine (sum_le_sum_of_subset_of_nonneg a.fault_cover (fun _ _ _ => g.public_nn ..)).trans
    (ht.trans ?_)
  rw [mul_assoc _ tiny (g.bill F)]
  exact mul_le_mul_of_nonneg_left a.small (show (0:ℚ) ≤ 4*periods by positivity)

theorem as_time :
    sumOver g T (fun _ U => if word g U ∈ a.failures then 1 else 0)
        ≤ 4*periods*tiny*g.bill F := by
  have he := label_bill a.clock (fun i => if i ∈ a.failures then 1 else 0)
  have ht : (g.labels P h).filter (fun i => i ∈ a.failures)=a.failures := by
    ext i;exact mem_filter.trans ⟨And.right,fun hh => ⟨(mem_filter.mp hh).1,hh⟩⟩
  simp only [ite_mul,one_mul,zero_mul,←sum_filter,ht] at he
  exact he.trans_le a.only_once
end Scene

end Season
end Era
end
end R85
