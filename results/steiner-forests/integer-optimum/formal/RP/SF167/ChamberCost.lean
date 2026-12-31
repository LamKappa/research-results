import RP.SF167.RegularGroup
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


theorem load_nn (J) (t) : 0 ≤ B.load J t := sum_nonneg fun _ _ => B.cost_nn _ _

theorem private_pay (ht : t ∈ T) (hp : privateTime g P F t J)
    (hn : a.usualGroup t (chamber g t J)) :
    2*Price.a+2*B.adjust J ≤ B.load J t+leakage a t J := by
  have he : B.load J t = ∑ U ∈ traffic g P F t J,B.seat J ⟨t,U⟩ := by
    apply sum_congr rfl
    intro U hu
    have hv : a.normal t U := by
      change a.usualGroup t (holder g t U)
      rwa [same_load (a:=a) ht hu]
    exact B.charge_site (a.ordinary_group ht (mem_filter.mp hu).1 hv).1
      (oneAt a.clock ht hp hu)
  by_cases hJ : chosenLast g P F h T J
  · rw [he]
    exact le_add_of_le_of_nonneg (B.simultaneous ht hp hJ) (leak_nn a t J)
  rw [(B.adjust_off hJ).1]
  by_cases h₂ : low g P F t J
  · rw [leakage,ite_eq_left ⟨hp,h₂,hJ⟩]
    linarith only [B.load_nn J t]
  have h₃ : (3:ℚ) ≤ count g P F t J := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne
      (occupied_two (private_iff.mp hp).1) (Ne.symm h₂))
  rw [he]
  simp only [seat,ite_eq_right hJ,sum_const,nsmul_eq_mul]
  unfold count at h₃
  linarith only [leak_nn a t J, mul_le_mul_of_nonneg_right h₃ Price.g0.le]

theorem irregular_owner (ht : t ∈ T) (hJ : J ∈ presentOwners g P F t C) :
    2*B.adjust J ≤ B.load J t+leakage a t J+
      (if longWait g P F h T t J then 2*Price.K else 0) := by
  split
  · linarith only [B.load_nn J t,leak_nn a t J,B.cap_adjust J]
  next hn =>
    rcases (occupied_two (present_at.mp hJ).1).eq_or_lt with h₂|h₂
    · have hl := sum_le_sum fun U (hu : U ∈ traffic g P F t J) => B.two_paid ht hu h₂.symm
      unfold count at h₂
      rw [sum_const,nsmul_eq_mul,←h₂,Nat.cast_ofNat] at hl
      unfold load
      linarith only [hl,leak_nn a t J]
    have hf : ¬chosenLast g P F h T J := fun h => hn ⟨h₂,h⟩
    rw [(B.adjust_off hf).1]
    linarith only [B.load_nn J t,leak_nn a t J]

set_option maxHeartbeats 220000 in
theorem chamber_cost (ht : t ∈ T) (hC : C ∈ clusters g t) :
    2*Price.a+(∑ J ∈ presentOwners g P F t C,2*B.adjust J) ≤
      (∑ J ∈ presentOwners g P F t C,(B.load J t+leakage a t J)) +
      3*gap g P F T a.scale a.shift t C := by
  have hp := at_least_one a.clock ht hC
  have hn := card_pos.mpr hp
  by_cases hu : a.usualGroup t C
  · have hh := hu
    unfold usualGroup at hh
    rw [gap,ite_eq_left hh,mul_zero,add_zero]
    rcases (Nat.succ_le_of_lt hn).eq_or_lt with h₁|h₁
    · obtain ⟨J,he⟩ := card_eq_one.mp h₁.symm
      have hc := (present_at.mp (show J ∈ presentOwners g P F t C from he.symm ▸
        mem_singleton_self J)).2
      rw [he,sum_singleton,sum_singleton]
      have ph : privateTime g P F t J := by unfold privateTime; rw [hc,he]
      have hq : a.usualGroup t (chamber g t J) := by rw [hc];exact hu
      have hx := B.private_pay ht ph hq
      exact hx
    have hh := sum_le_sum fun J (hj : J ∈ presentOwners g P F t C) =>
      le_add_of_le_of_nonneg (B.share ht hu hj h₁) (leak_nn a t J)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_div_cancel₀ _
      (Nat.cast_pos.mpr hn : (0:ℚ)<_).ne'] at hh
    exact hh
  unfold usualGroup at hu
  rw [gap,ite_eq_right hu,mul_one]
  have hb := sum_le_sum fun J (hj : J ∈ presentOwners g P F t C) => B.irregular_owner ht hj
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul] at hb
  have hm := one_future a.clock ht (Subset.refl (presentOwners g P F t C))
  have hx := Nat.cast_le (α:=ℚ) |>.mpr hm
  rw [Nat.cast_one] at hx
  have hk : 0 ≤ 2*Price.K := by norm_num [Price.K,Price.grid]
  have ha : 2*Price.a+2*Price.K ≤ 3 := by
    norm_num [Price.a,Price.K,Price.grid,activityRate]
  linarith only [hb,mul_le_mul_of_nonneg_right hx hk,ha]

end Brief
end
end R67.Era.Season.Scene
