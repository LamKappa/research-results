import RP.SF167.OrdinaryPrice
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


def multiple (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (i : Mask D) := nonSingle g F T i / g.publicTime P h i
def highNormal (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V)
    (b : Occ V E) :=
  if weight g F b=1 then (0:ℚ) else normalWeight g P F T J b

omit [Fintype E] [DecidableEq D] in
theorem fractions (a : Scene g P F h Y T) (hi : i∈g.labels P h) :
    let q := multiple g P F h T i
    let y := g.publicTime P h i
    0≤q ∧ q≤1 ∧ q*y=nonSingle g F T i ∧ (1-q)*y=singleTime g F T i ∧
      (1/2+Price.hinge (Pricing.fraction g P h i) q)*y=averageSaving g P F h T i := by
  intro q y
  have ht : 0<y := Net.exposure_iff.mpr hi
  have hz : 0 ≤ nonSingle g F T i := non_nn ..
  have hh : singleTime g F T i+nonSingle g F T i=y := two_parts a i
  have he : q*y=nonSingle g F T i := div_mul_cancel₀ _ ht.ne'
  refine ⟨div_nonneg hz ht.le,(div_le_one ht).mpr (by linarith only [hh,single_nn g F T i]),
    he,by linarith only [he,hh],?_⟩
  have hx : (2*q-1-Pricing.fraction g P h i)*y=difference g P F h T i := by
    unfold difference
    change _ = y - _ - _*y
    linarith only [hh,he]
  unfold Price.hinge averageSaving biasBonus
  rw [←hx,←zero_mul y,←max_mul_of_nonneg _ _ ht.le]
  unfold y
  ring_nf

omit [Fintype E] [DecidableEq D] in
theorem priority_disjoint (hJ : chosenLast g P F h T J)
    (hp : Pricing.priority g P h (finalMask g P F T J)=true)
    (hi : i ∈ otherBasic a J) (hpr : Pricing.priority g P h i=true) :
    avoids i (finalMask g P F T J) := by
  have he := other_sub a J hi
  have hx := last_posted a.clock (qualified a.clock hJ).1
  intro d hd
  by_contra ho
  exact (mem_erase.mp hi).1 (Net.exclusive a.history he hx ((Pricing.preferred a.history he).mp hpr)
    ((Pricing.preferred a.history hx).mp hp) hd ho)

omit [Fintype E] [DecidableEq D] in
theorem high_time (a : Scene g P F h Y T) (hi : i ∈ g.labels P h)
    (hh : Pricing.priority g P h i=true → avoids i (finalMask g P F T J)) :
    total (timesOf g T i) (highNormal g P F T J) ≤
    min (multiple g P F h T i) (Pricing.fraction g P h i)*g.publicTime P h i := by
  rw [min_mul_of_nonneg _ _ (g.public_nn ..),(fractions a hi).2.2.1]
  apply le_min
  · apply total.le
    intro b _
    unfold highNormal
    split
    · exact le_rfl
    exact (normal_nn ..).2
  apply le_trans _ (ordinary_cap a hi hh)
  apply total.le
  intro b _
  unfold highNormal
  split
  · exact (normal_nn ..).1
  exact le_rfl

def surcharge (J : Finset V) (i : Mask D) :=
  if i ∈ a.designated B.v J then 0 else (B.phase J).U

theorem surcharge_limit (J : Finset V) (i : Mask D) :
    0≤B.surcharge J i ∧ B.surcharge J i ≤ Price.a/4 := by
  have he := B.timing J
  have hh := he.a1
  have hx := he.hi
  unfold surcharge
  split <;> constructor <;> linarith only [he.U,hh,hx,Price.gK,Price.g0]

theorem unit_claim (hJ : chosenLast g P F h T J) (hi : i ∈ otherBasic a J)
    (hk : i ∈ B.menu.enabled) (hn : ¬briefTime g P F h T J i) (hb : b ∈ timesOf g T i)
    (hcap : B.kind i≠.capOrd) :
    B.seat J b ≤ B.reduced J+(Price.a/4-B.surcharge J i)*normalWeight g P F T J b+
      2*B.surcharge J i*highNormal g P F T J b := by
  have he := (mem_times.mp hb).2
  have hne := (mem_erase.mp hi).1
  have hp : B.extraSeat J b ↔ weight g F b≠1 := by simp [extraSeat,he,hn,hk,hcap]
  simp only [seat,ite_eq_left hJ,highNormal,normalWeight,premium,he,ite_eq_right hne,
    hp,surcharge]
  unfold reduced perSeat
  by_cases hw : weight g F b = 1 <;> simp only [hw,ne_eq,not_true_eq_false,not_false_eq_true,ite_false,ite_true]
  all_goals split_ifs <;> apply le_of_eq <;> ring

end Brief
end
end R67.Era.Season.Scene
