import RP.SF167.ResidualRows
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
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable {go : Bool}


def liveAct (J : Finset V) := (young a J).filter (fun i => 0 < B.activation R J i)
def mustPay (J : Finset V) (go : Bool) (b : Occ V E) :=
  if go then
    if letter g b ∈ B.liveAct R J then (if weight g F b=2 then 1 else 0)
    else idleAt a J b
  else B.wantAt R .empty J b

def triggerPay (i j : Mask D) :=
  if i≠j ∧ j (B.firstName i)≠0 then (1:ℚ) else 0
def collateral (J : Finset V) (go : Bool) (i : Mask D) :=
  if go then (∑ j ∈ B.liveAct R J,B.triggerPay j i) else 0

theorem active_source (hi : i ∈ B.liveAct R J) :
    i ∈ young a J ∧ Pricing.priority g P h i=true ∧ i (B.firstName i) ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  have ht : Price.flexible (B.kind i) (B.state i) = true := by
    by_contra hn
    rw [activation,Stats.active,ite_eq_right hn] at h₂
    exact (lt_irrefl _ h₂).elim
  obtain ⟨hk,hh⟩ := Bool.and_eq_true_iff.mp ht
  exact ⟨h₁,by rw [←B.pref,eq_of_beq hk];rfl,B.law.marks _ ((B.present i).mp hh) center⟩

theorem collateral_nn (J : Finset V) (go : Bool) (i : Mask D) : 0 ≤ B.collateral R J go i := by
  rw [collateral]
  split
  · exact sum_nonneg fun _ _ => by unfold triggerPay;split <;> norm_num
  exact le_rfl

theorem compensate (hi : i ∈ B.activate R J go) (hne : i≠j) (hj : j (B.firstName i)≠0) :
    1 ≤ B.collateral R J go j := by
  obtain ⟨h₁,h₂,h₃,_⟩ := mem_filter.mp hi
  rw [collateral,ite_eq_left h₂]
  have hv : i ∈ B.liveAct R J := mem_filter.mpr ⟨h₁,h₃⟩
  exact (show (1:ℚ) = B.triggerPay i j from (ite_eq_left ⟨hne,hj⟩).symm).trans_le
    (single_le_sum (f:=fun i => B.triggerPay i j)
      (fun _ _ => by unfold triggerPay;split <;> norm_num) hv)

theorem credit_limit (J : Finset V) :
    total (book g T) (fun b => B.collateral R J true (letter g b)) ≤
      ∑ i ∈ B.liveAct R J,Pricing.fraction g P h i*g.publicTime P h i := by
  rw [total.row a.clock (B.collateral R J true)]
  simp only [collateral,ite_true,sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',hp,hn⟩ := B.active_source R hi
  have hh := Pricing.other_mentions a.history (mem_filter.mp hi').1 hp hn
  simpa only [triggerPay,ite_mul,one_mul,zero_mul,← sum_filter] using hh

theorem active_gain (hi : i ∈ B.liveAct R J) :
    B.activation R J i = (B.counts R J i).across+(B.counts R J i).away-
      (B.counts R J i).one-Pricing.fraction g P h i*g.publicTime P h i := by
  have h₁ := (mem_filter.mp hi).2
  unfold activation Stats.active at h₁ ⊢
  rw [B.duration_eq R] at h₁ ⊢
  split at h₁
  next h₀ =>
    rw [ite_eq_left h₀,max_eq_right ((lt_max_iff.mp h₁).resolve_left (lt_irrefl _)).le]
  exact (lt_irrefl _ h₁).elim

theorem collect_gain (J : Finset V) :
    B.gain R J = ∑ i ∈ B.liveAct R J, B.activation R J i := by
  symm
  apply sum_subset (filter_subset ..)
  intro i hi hn
  apply le_antisymm (le_of_not_gt (fun hh => hn (mem_filter.mpr ⟨hi,hh⟩)))
  unfold activation Stats.active
  split
  · exact le_max_left ..
  exact le_rfl

end Brief
end
end R67.Era.Season.Scene
