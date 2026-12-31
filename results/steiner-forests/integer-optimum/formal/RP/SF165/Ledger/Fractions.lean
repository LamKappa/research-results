import RP.SF165.Rate.Permission
import RP.SF165.Supply.Bias.Terms
import RP.SF165.Ledger.BasicDays

/-! Single and multiple time fractions are taken on the entire row.
The first physical encounter never sets these values. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

open R67.Era.Season.Scene.Brief (realUse one_floor singleTime nonSingle more two_parts young
  exclusive waiting withinOwners switchable stranded mixed position_exclusive width_positive)
open Supply.Pins (span span_time span_one fullDues wallet later live)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}
    {N : Registers a} {f n : Occ V E → ℚ} {R : Finset D}

variable {g₀ : Finset V → Occ V E → ℚ}

open Supply.Period (limitPrice vacant vacant_cost vacant_timely vacant_fee)
open Supply.Pins (timelyOnly Held)

open R67.Era.Season.Scene.Brief (normalWeight ordinary_cap otherBasic normal_nn)

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more)

def freq (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E)) (i : Mask D) :=
  nonSingle g F T i/g.publicTime P h i

omit [DecidableEq D] in
theorem on_total (a : Season.Scene g P F h Y T) (hi : i ∈ g.labels P h) :
    let y := g.publicTime P h i
    let q := freq g P F h T i
    0≤q ∧ q≤1 ∧ q*y=nonSingle g F T i ∧ (1-q)*y=singleTime g F T i := by
  have ht := two_parts a i
  have ht' := single_nn g F T i
  have hx := Net.exposure_iff.mpr hi
  have hz : nonSingle g F T i/g.publicTime P h i*g.publicTime P h i=nonSingle g F T i :=
    div_mul_cancel₀ _ hx.ne'
  exact ⟨div_nonneg (non_nn ..) hx.le,(div_le_one hx).mpr (by linarith only [ht,ht']),hz,
    by dsimp only [freq];linarith only [ht,hz]⟩

omit [DecidableEq D] in
theorem never_true (a : Season.Scene g P F h Y T) (hi : i ∈ g.labels P h)
    (hh : ¬a.edgeLabel i) :
    freq g P F h T i=1 ∧ ∀ o ∈ timesOf g T i,Era.weight g F o≠1 := by
  have hn (o) (ho : o ∈ timesOf g T i) (he : Era.weight g F o=1) : False :=
    hh ((mem_times.mp ho).2 ▸ Brief.true_single a (mem_times.mp ho).1 he)
  have hz : singleTime g F T i=0 := by
    apply sum_eq_zero
    intro o ho
    simp only [ite_eq_right (hn o ho),zero_mul]
  have ht := two_parts a i
  rw [hz,zero_add] at ht
  exact ⟨by rw [freq,ht,div_self (Net.exposure_iff.mpr hi).ne'],hn⟩

omit [DecidableEq D] in
theorem wide_le (a : Season.Scene g P F h Y T) (i : Mask D) :
    more g F T i ≤ g.publicTime P h i := by
  rw [←one_mul (g.publicTime P h i),←total.amount a.clock]
  apply total.le
  intro o _
  split <;> norm_num

omit [DecidableEq D] in
theorem unit_lower (a : Season.Scene g P F h Y T) (i : Mask D) :
    -(g.publicTime P h i) ≤ Supply.Bias.unitPay g P F h T i := by
  rw [Supply.Bias.unitPay]
  have hz : 0 ≤ max 0 (2*nonSingle g F T i-(1+Pricing.fraction g P h i)*g.publicTime P h i) :=
    le_max_left ..
  linarith only [g.public_nn P h i,wide_le a i,hz]

omit [DecidableEq D] in
theorem unit_eq (a : Season.Scene g P F h Y T) (hi : i ∈ g.labels P h) :
    let f := Pricing.fraction g P h i
    let q := freq g P F h T i
    let y := g.publicTime P h i
    Supply.Bias.unitPay g P F h T i = (1+Rate.hinge f q)*y/2-more g F T i := by
  intro f q y
  have he : q*y=nonSingle g F T i := (on_total a hi).2.2.1
  have hy : 0 ≤ y := g.public_nn ..
  rw [Supply.Bias.unitPay,Rate.hinge,add_mul (1:ℚ) (max 0 (2*q-1-f)) y,one_mul,max_mul_of_nonneg _ _ hy,zero_mul]
  have hm : (2*q-1-f)*y=2*nonSingle g F T i-(1+f)*y := by linarith only [he]
  rw [hm]

omit [DecidableEq D] in
theorem face_eq (a : Season.Scene g P F h Y T) (hi : i ∈ g.labels P h) :
    Supply.Bias.face g P F h T i =
      Rate.back (Pricing.fraction g P h i) (freq g P F h T i)*g.publicTime P h i := by
  rw [Supply.Bias.face,Rate.back,min_mul_of_nonneg _ _ (g.public_nn ..),sub_mul,mul_assoc,
    (on_total a hi).2.2.1,one_mul]

omit [DecidableEq D] in
theorem mute_face (a : Season.Scene g P F h Y T) (hi : i ∈ g.labels P h)
    (hh : ¬a.edgeLabel i) :
    Supply.Bias.face g P F h T i = Pricing.fraction g P h i*g.publicTime P h i := by
  rw [face_eq a hi,Rate.back,(never_true a hi hh).1]
  norm_num only [mul_one,show (2:ℚ)-1=1 by norm_num]
  rw [min_eq_right (Pricing.exposure_fraction a.history hi).2.1]

end
end R65.Ledger
