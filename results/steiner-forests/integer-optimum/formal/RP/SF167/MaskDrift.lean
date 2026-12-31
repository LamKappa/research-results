import RP.SF167.MaskSums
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


def brightOther (a : Scene g P F h Y T) (J : Finset V) :=
  (forced a J).erase (finalMask g P F T J)
def biasBill (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :=
  Pricing.fraction g P h i*g.publicTime P h i/2
def averageSaving (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (i : Mask D) :=
  g.publicTime P h i/2 + biasBonus g P F h T i
def chance (J : Finset V) (go : Bool) (i : Mask D) :=
  (fair D).avg (fun u => oddVal i (B.singleMask R J go u))
def payment (J : Finset V) (j i : Mask D) :=
  if j ≠ i ∧ i (B.start J j) ≠ 0 then g.publicTime P h i/2 else 0
def actualSaving (J : Finset V) (go : Bool) (i : Mask D) :=
  total (timesOf g T i) (fun b => expectedAt (weight g F b) (B.chance R J go i))

omit [Fintype E] [DecidableEq D] in
theorem bright_sub (a : Scene g P F h Y T) (J : Finset V) :
    brightOther a J ⊆ otherBasic a J :=
  erase_subset_erase _ (filter_subset ..)

omit [Fintype E] [DecidableEq D] in
theorem other_sub (a : Scene g P F h Y T) (J : Finset V) :
    otherBasic a J ⊆ g.labels P h := (erase_subset _ _).trans (filter_subset ..)

theorem payment_nn (J : Finset V) (j i : Mask D) : 0 ≤ B.payment J j i := by
  unfold payment
  split
  · exact div_nonneg (g.public_nn ..) (by norm_num)
  exact le_rfl

theorem forced_budget (hl : Pricing.priority g P h (finalMask g P F T J)=true)
    (hj : j ∈ brightOther a J) :
    (∑ i ∈ otherBasic a J,B.payment J j i) ≤ biasBill g P h j := by
  have hx := (mem_erase.mp hj).2
  have hb := (mem_filter.mp hx).1
  have hy := Pricing.other_mentions a.history (mem_filter.mp hb).1 (bright hl hx)
    (B.name_active hb).2
  have hu := sum_le_sum_of_subset_of_nonneg (f:=B.payment J j) (other_sub a J)
    (fun _ _ _ => B.payment_nn ..)
  apply hu.trans
  simp only [payment,biasBill,←sum_filter,div_eq_mul_inv,←sum_mul]
  exact mul_le_mul_of_nonneg_right hy (by norm_num)

theorem chance_range (J : Finset V) (go : Bool) (i : Mask D) :
    0 ≤ B.chance R J go i ∧ B.chance R J go i ≤ 1 := by
  constructor
  · exact (fair D).lower (fun u => (odd_range i (B.singleMask R J go u)).1)
  exact ((fair D).mono (fun u => (odd_range i (B.singleMask R J go u)).2)).trans_eq
    ((fair D).const 1)

theorem traded (hJ : chosenLast g P F h T J)
    (hl : Pricing.priority g P h (finalMask g P F T J)=true)
    (hi : i ∈ otherBasic a J) :
    averageSaving g P F h T i+(if i ∈ brightOther a J then biasBill g P h i else 0) ≤
      B.actualSaving R J go i+∑ j ∈ brightOther a J,B.payment J j i := by
  obtain ⟨hne,hp⟩ := mem_erase.mp hi
  have hpay : 0 ≤ ∑ j ∈ brightOther a J,B.payment J j i :=
    sum_nonneg fun _ _ => B.payment_nn ..
  have he : i ∈ brightOther a J ↔ 0 < difference g P F h T i := by
    simp [brightOther,forced,hne,hp]
  by_cases hx : i ∈ brightOther a J
  · apply le_add_of_le_of_nonneg _ hpay
    rw [ite_eq_left hx,averageSaving,biasBonus,max_eq_right (he.mp hx).le,
      actualSaving,count_value a.clock]
    have h₁ : B.chance R J go i=1 := B.bright_rate R hl (mem_erase.mp hx).2
    rw [h₁]
    unfold difference biasBill
    exact le_of_eq (by ring)
  rw [ite_eq_right hx,add_zero,averageSaving,biasBonus,max_eq_left
    (le_of_not_gt (mt he.mpr hx)),zero_div,add_zero]
  by_cases ha : ∀ j ∈ forced a J,j ≠ finalMask g P F T J → i (B.start J j)=0
  · have hf : B.chance R J go i=1/2 := B.basic_fair R hJ hi ha
    apply le_add_of_le_of_nonneg _ hpay
    rw [actualSaving,count_value a.clock,hf]
    exact le_of_eq (by ring)
  push Not at ha
  obtain ⟨j,hj,hne,hj'⟩ := ha
  have hv : j ∈ brightOther a J := mem_erase.mpr ⟨hne,hj⟩
  have h₂ : j≠i := fun h => hx (h ▸ hv)
  apply le_add_of_nonneg_of_le
  · apply total.nn
    exact fun _ _ => (payable (B.chance_range R J go i).1 (B.chance_range R J go i).2).1
  exact (show g.publicTime P h i/2=B.payment J j i from (ite_eq_left ⟨h₂,hj'⟩).symm).trans_le
    (single_le_sum (fun _ _ => B.payment_nn ..) hv)

theorem no_duplicate (hJ : chosenLast g P F h T J)
    (hl : Pricing.priority g P h (finalMask g P F T J)=true) (go : Bool) :
    (∑ i ∈ otherBasic a J,averageSaving g P F h T i) ≤
      ∑ i ∈ otherBasic a J,B.actualSaving R J go i := by
  have he := sum_le_sum (s:=otherBasic a J) (fun _ h => B.traded R (go:=go) hJ hl h)
  have h₁ := sum_le_sum (s:=brightOther a J) (fun _ h => B.forced_budget hl h)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (bright_sub a J),sum_comm (s:=otherBasic a J) (t:=brightOther a J)] at he
  linarith only [he,h₁]

end Brief
end
end R67.Era.Season.Scene
