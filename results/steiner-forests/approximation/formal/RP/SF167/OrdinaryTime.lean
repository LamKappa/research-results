import RP.SF167.Accommodate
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


def normalWeight (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (b : Occ V E) :=
   if cheap g P F T b.1 J (letter g b) then (0:ℚ) else 1
def notTwice (g : Net V E D) (T : Finset (Era V E)) (i : Mask D) :=
  total (timesOf g T i) (fun b => if TwiceAt g b.1 i then 0 else 1)

omit [Fintype E] [DecidableEq D] tune in
theorem normal_nn (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (b : Occ V E) :
    0 ≤ normalWeight g P F T J b ∧ normalWeight g P F T J b ≤ 1 := by
  unfold normalWeight;split <;> norm_num

omit [Fintype E] [DecidableEq D] in
theorem count_ordinary (a : Scene g P F h Y T) (hi : i ∈ g.labels P h) :
    notTwice g T i+g.publicTime P h i ≤ 2*g.lastVisit P h i := by
  obtain ⟨d,hd,he⟩ := last_paid a.history hi
  let f (q : Era V E) := if TwiceAt g q i then (0:ℚ) else 1
  have ht : notTwice g T i = ∑ q ∈ T,f q * (events g q i * q.len) := by
    unfold notTwice
    rw [←total.within,total.over,sumOver]
    apply sum_congr rfl
    intro q _
    change (∑ U ∈ g.active q.old,(if word g U=i then f q else 0)*q.len)=_
    simp only [ite_mul,zero_mul,←sum_filter,sum_const,nsmul_eq_mul]
    change events g q i * (f q*q.len) = _
    ring
  rw [ht,he,Net.death,use_name a.clock a.history,during,use_time a.clock,←sum_add_distrib,
    mul_sum]
  apply sum_le_sum
  intro q _
  by_cases hw : waits g q d
  · rw [timeAt,ite_eq_left hw]
    by_cases h₂ : TwiceAt g q i
    · have hu : events g q i=2 := by unfold events;rw [show (showing g q i).card = 2 from h₂];norm_num
      simp [f,h₂,hu]
    have hn := at_most g q hd
    unfold events at hn
    have hl : (showing g q i).card ≤ 2 := by exact_mod_cast hn
    unfold TwiceAt at h₂
    have hx : events g q i ≤ 1 := by
      unfold events
      exact_mod_cast (show (showing g q i).card≤1 by omega)
    rw [show f q=1 from ite_eq_right h₂,one_mul]
    linarith only [mul_le_mul_of_nonneg_right hx q.pos.le]
  simp [events,vanished g q hd hw,timeAt,hw]

omit [Fintype E] [DecidableEq D] in
theorem ordinary_cap (a : Scene g P F h Y T) (hi : i ∈ g.labels P h)
    (hx : Pricing.priority g P h i=true → avoids i (finalMask g P F T J)) :
    total (timesOf g T i) (normalWeight g P F T J) ≤ Pricing.fraction g P h i*g.publicTime P h i := by
  by_cases hp : Pricing.priority g P h i=true
  · have h₀ : total (timesOf g T i) (normalWeight g P F T J)=notTwice g T i := by
      apply total.eq
      intro b hb
      simp [normalWeight,cheap,(mem_times.mp hb).2,hx hp]
    rw [h₀,Pricing.exposure_time hi hp]
    exact le_sub_iff_add_le.mpr (count_ordinary a hi)
  rw [(Pricing.exposure_fraction a.history hi).2.2 (Bool.eq_false_iff.mpr hp),
    ←total.amount a.clock]
  exact total.le fun _ _ => (normal_nn ..).2

include a in
omit [Fintype E] [DecidableEq D] in
theorem touched_clock (hJ : chosenLast g P F h T J)
    (hn : Pricing.priority g P h (finalMask g P F T J)=false)
    (hi : i ∈ otherBasic a J) (hd : i d ≠ 0) (hd' : finalMask g P F T J d ≠ 0) :
    θ g P F h T J ≤ Pricing.fraction g P h i := by
  let H := finalMask g P F T J
  obtain ⟨h₁,he⟩ := mem_erase.mp hi
  have hx := (mem_filter.mp he).1
  have hh := (mem_filter.mp (head_basic (a:=a) hJ)).1
  have hy := Net.exposure_iff.mpr hx
  have hl : g.publicTime P h i+g.publicTime P h H ≤ 2*age g P F T J := by
    have hz : {i,H} ⊆ g.mentions P h d := insert_subset (mem_filter.mpr ⟨hx,hd⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hh,hd'⟩))
    have hv := sum_le_sum_of_subset_of_nonneg (f:=g.publicTime P h) hz (fun _ _ _ => g.public_nn ..)
    rw [sum_pair h₁,Net.all_visits a.history,equiv_age a hd'] at hv
    exact hv
  have hw := Net.after_user (g:=g) (P:=P) (h:=h) hd
  rw [equiv_age a hd'] at hw
  refine le_min (theta_range a hJ).2 ?_
  have h₀ : 0 < 2*age g P F T J-g.publicTime P h H := by linarith only [hy,hl]
  have h₂ : θ g P F h T J = g.publicTime P h H/(2*age g P F T J-g.publicTime P h H) := by
    simp [θ,hn,H]
  rw [h₂,le_sub_iff_add_le,le_div_iff₀ hy]
  have hc := mul_le_mul_of_nonneg_left (show g.publicTime P h i ≤
      2*age g P F T J-g.publicTime P h H by linarith only [hl]) (theta_range a hJ).1.le
  rw [h₂,div_mul_cancel₀ _ h₀.ne'] at hc
  linarith only [hc,hw,hl]
end Brief
end
end R67.Era.Season.Scene
