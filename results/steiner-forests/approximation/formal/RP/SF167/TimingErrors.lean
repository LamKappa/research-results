import RP.SF167.JoinedBudget
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)

open Sweep
def frequency := ((B.n:ℚ)+1)*(arity B.n:ℚ)

theorem small_time : 4*B.frequency*tiny ≤ ε ∧ tiny ≤ ε := by
  have ht : (1:ℚ) ≤ arity B.n := by exact_mod_cast arity_pos B.n
  have hx : (1:ℚ) ≤ B.frequency := by
    simpa only [one_mul,frequency] using mul_le_mul
      (show (1:ℚ)≤B.n+1 by linarith only [Nat.cast_nonneg (α:=ℚ) B.n]) ht
      zero_le_one (by positivity)
  have h₁ : ↑(10^9*(B.n+1)*arity B.n*visits^3:ℕ) ≤ (baseRank:ℚ) := Nat.cast_le.mpr B.large
  push_cast at h₁
  have h₂ : 4*B.frequency*tiny ≤ ε := by
    rw [tiny,one_div,←div_eq_mul_inv,div_le_iff₀ positive_base]
    have h₀ := mul_le_mul_of_nonneg_left h₁ eps_pos.le
    unfold frequency at *
    norm_num [visits,periods,ε] at h₀ ⊢
    linarith only [hx,h₀]
  exact ⟨h₂, (le_mul_of_one_le_left tiny_pos.le
    (show (1:ℚ)≤4*B.frequency by linarith only [hx])).trans h₂⟩

def marked (J : Finset V) :=
  B.menu.enabled.filter fun i => a.known i ∧ J ∈ owners g P F i
def exposedNames (J : Finset V) := (B.marked J).biUnion fun i => (B.menu.packet i).items
def taxed (J : Finset V) := (g.labels P h).filter fun i => a.early i J ∧ B.panel.hit (B.marked J) i

theorem counted (J : Finset V) : (B.marked J).card ≤ a.cap J*(2*B.n) := by
  let f := Tickets.col (Badge.displayed g P h B.n) id
  have hi : B.marked J ⊆ (a.pivot J).biUnion f := by
    intro i hi
    obtain ⟨hi,hk,hJ⟩ := mem_filter.mp hi
    obtain ⟨d,hd,h₀⟩ := a.pivots hk hJ
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨B.shown hi,h₀⟩⟩
  exact (card_le_card hi).trans ((card_biUnion_le_card_mul _ _ (2*B.n)
    (fun d _ => Badge.exposed_small a.history B.first d)).trans
      (Nat.mul_le_mul_right _ (a.basis J).length))

theorem exposed_bound (J : Finset V) :
    (B.exposedNames J).card ≤ a.cap J*(2*B.n)*arity B.n :=
  (card_biUnion_le_card_mul _ _ (arity B.n) (fun i hi =>
    (Nat.le_succ _).trans (B.slim i (mem_filter.mp hi).1))).trans
      (Nat.mul_le_mul_right _ (B.counted J))

omit [Fintype E] [DecidableEq D] in
theorem earlier (a : Scene g P F h Y T) (hr : t ∈ T) (hv : a.cap J < count g P F t J) :
    t.finish ≤ a.previous J := by
  have ht := a.clock.balance t hr
  rw [zero_add] at ht
  rw [←ht]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hq',h₀⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hq',hv.trans_le (count_mono (a.clock.nested hq' hr h₀).1)⟩
  exact fun _ _ _ => (Era.pos _).le

theorem taxed_bound (J : Finset V) :
    ∑ i ∈ B.taxed J,g.publicTime P h i ≤ 4*B.frequency*charge g P F T J (a.cap J) := by
  have ht (i) (hi : i ∈ B.taxed J) : ∃ d ∈ B.exposedNames J,i d ≠ 0 := by
    obtain ⟨_,_,j,hj,d,hd,he⟩ := mem_filter.mp hi
    exact ⟨d,mem_biUnion.mpr ⟨j,hj,hd⟩,he⟩
  have hx (q) (hq : q ∈ T) (U) (hu : U ∈ g.active q.old) (hi : word g U ∈ B.taxed J) :
      q.finish ≤ a.previous J := earlier a hq (a.early_at hq hu (mem_filter.mp hi).2.1)
  apply (funded_prefix a.clock (a.previous_nn J) (filter_subset ..) ht hx).trans
  rw [←a.previous_sum,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (a.previous_nn _)
  have he : ((B.exposedNames J).card:ℚ) ≤ ↑(a.cap J*(2*B.n)*arity B.n) := Nat.cast_le.mpr (B.exposed_bound J)
  push_cast at he
  unfold frequency
  linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℚ) (a.cap J))
    (Nat.cast_nonneg (α:=ℚ) (arity B.n))]
end Brief
end
end R67.Era.Season.Scene
