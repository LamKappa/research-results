import RP.SF85.TreeDues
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
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)


def source (v : Board a cfg s₀ τ) (i j : Mask D) :=
  if i ∈ v.menu.enabled ∧ j ∈ v.dial.touched i then v.charged j else 0

def outgo (Z : Finset (Mask D)) (j : Mask D) := ∑ i ∈ Z,v.source i j
def netAt (Z : Finset (Mask D)) (j : Mask D) :=
  (if j ∈ Z then v.debit j else 0)-v.outgo Z j

theorem source_bounds (i j : Mask D) : 0≤v.source i j ∧ v.source i j ≤ v.charged j := by
  have ht := (v.external_ok j).1
  unfold source;split
  · exact ⟨ht,le_rfl⟩
  exact ⟨le_rfl,ht⟩

theorem same_zero (i : Mask D) : v.source i i=0 :=
  ite_eq_right (fun h => (mem_filter.mp h.2).2.1 rfl)

theorem inactive (hi : i ∉ v.menu.enabled) : v.debit i=0 := by
  have ht : i ∉ v.dial.eligible := hi
  have h₀ : i ∉ v.dial.active := fun h => hi (v.dial.active_sub h)
  rw [debit,Rates.Pool.chargeRate,ite_eq_right h₀,ite_eq_right ht]

theorem aggregate (hi : i ∈ g.labels P h) :
    v.debit i*g.publicTime P h i ≤
    ∑ j ∈ g.labels P h, v.source i j*g.publicTime P h j := by
  by_cases ht : i ∈ v.menu.enabled
  · have he : (g.labels P h).filter (fun j => j ∈ v.dial.touched i)=v.dial.touched i := by
      ext j
      exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
    simp only [source,ht,true_and,ite_mul,zero_mul,←sum_filter,he]
    exact v.sound.incoming hi
  rw [v.inactive ht,zero_mul]
  exact sum_nonneg fun j _ => mul_nonneg (v.source_bounds i j).1 (g.public_nn ..)

theorem outgo_bound {Z : Finset (Mask D)} {N : ℕ} (hz : Z.card ≤ N) (i : Mask D) :
    v.outgo Z i ≤ (N:ℚ)*v.charged i := by
  have ht := sum_le_sum (s:=Z) fun j _ => (v.source_bounds j i).2
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz) (v.external_ok _).1)

theorem other_bound {Z : Finset (Mask D)} {N : ℕ} (hz : Z.card ≤ N+1) (hi : i ∈ Z) :
    v.outgo Z i ≤ (N:ℚ)*v.charged i := by
  have ht : (Z.erase i).card≤N := by rw [card_erase_of_mem hi];omega
  rw [outgo,←add_sum_erase _ _ hi,v.same_zero,zero_add]
  exact v.outgo_bound ht _

theorem incoming_all {Z : Finset (Mask D)} (hz : Z ⊆ g.labels P h) :
    ∑ i ∈ g.labels P h,v.netAt Z i*g.publicTime P h i ≤ 0 := by
  have ht := sum_le_sum fun i hi => v.aggregate (i:=i) (hz hi)
  have he : (g.labels P h).filter (fun i => i ∈ Z) = Z := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr hz]
  simp only [netAt,outgo,sub_mul,ite_mul,zero_mul,sum_sub_distrib,←sum_filter,he,sum_mul]
  rw [sum_comm (s:=g.labels P h),sub_nonpos]
  exact ht

end Board
end Scene
end Season
end Era
end
end R85
