import RP.SF167.PolicyCaps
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

variable {run : Finset V → Bool} {primary : Bool}

def listedMenu (primary : Bool) := if primary then B.menu.primary g P h else B.menu

theorem legal (primary : Bool) : Law g P h (B.listedMenu primary) := by
  unfold listedMenu
  split
  · exact B.law.primary a.history
  exact B.law

theorem words_short (primary : Bool) :
    (B.listedMenu primary).near g P h Sweep.reach := by
  unfold listedMenu
  split
  · exact B.close.primary
  exact B.close

theorem no_bids (primary : Bool) :
    Denied g P h cfg (B.listedMenu primary) (prizes g P h B.s B.tol) := by
  unfold listedMenu
  split
  · exact B.failed.2
  exact B.failed.1

theorem picked_pref (hi : i ∈ B.chosen R (style true run J) J) :
    Pricing.priority g P h i=true := by
  have he := B.chosen_ok R hi
  apply he.2.1
  unfold style
  cases hr : run J <;> simp
  exact False.elim (he.2.2.2 (by simp [style,hr]))

theorem enabled (hi : i ∈ B.chosen R (style primary run J) J) :
    i ∈ (B.listedMenu primary).enabled := by
  unfold listedMenu
  split
  next hp =>
    subst primary
    exact mem_filter.mpr ⟨(B.chosen_ok R hi).1,(Pricing.preferred a.history
      (mem_filter.mp hi).1).mp (B.picked_pref R hi)⟩
  exact (B.chosen_ok R hi).1

def tariff (m : Mode) (J U : Finset V) :=
  if word g U ∈ B.chosen R m J then p*B.income R m J U else 0

theorem capacity (primary : Bool) (run : Finset V → Bool) (J U : Finset V) :
    let h := g.width F (Net.tag U) = 2 ∧ (primary = true ∨
        0 < g.width (B.trunk R J) (Net.tag U))
    let m := style primary run J
    0 ≤ B.tariff R m J U ∧ B.tariff R m J U ≤ if h then 2*p else p := by
  intro h m
  have ht : 0 ≤ (if h then 2*p else p) := by split <;> linarith only [p_pos]
  unfold tariff
  split
  next hi =>
    have hh := B.bounded R (mem_filter.mp hi).1 J m
    refine ⟨mul_nonneg p_pos.le hh.1,(mul_le_mul_of_nonneg_left hh.2 p_pos.le).trans ?_⟩
    have hmax : Stats.allowance m (B.band R J U) ≤ 2 := by
      cases B.band R J U <;> cases m <;> norm_num [Stats.allowance,Stats.vector]
    by_cases h₂ : h
    · rw [ite_eq_left h₂,mul_comm _ p]
      exact mul_le_mul_of_nonneg_left hmax p_pos.le
    rw [ite_eq_right h₂]
    apply mul_le_of_le_one_right p_pos.le
    rw [band,classify]
    split
    · exact le_rfl
    next =>
      split
      next he =>
        have hn := mt (fun h' => (show h from ⟨he,h'⟩)) h₂
        have hm : m = .lists := by simp [m,style,(not_or.mp hn).1]
        rw [ite_eq_right (not_or.mp hn).2,hm]
        simp [Stats.allowance,Stats.vector]
      exact zero_le_one
  exact ⟨le_rfl,ht⟩

theorem whole_row (m : Mode) (J : Finset V) (hi : i ∈ g.labels P h) :
    sumOver g T (fun _ U => if word g U = i then B.tariff R m J U else 0) ≤
    g.publicTime P h i := by
  have hq : sumOver g T (fun _ U => if word g U = i then B.tariff R m J U else 0) =
      total (timesOf g T i) (fun b => B.tariff R m J b.2) := by
    rw [←total.within,total.over]
  rw [hq]
  by_cases hv : i ∈ B.chosen R m J
  · have hx := (B.rate_total R hi J m).symm
    apply le_trans _ (B.cap_ok R hv)
    rw [hx,←total.scale]
    apply total.le
    intro b hb
    have hw := (mem_times.mp hb).2
    change word g b.2 = i at hw
    exact (ite_eq_left (hw.symm ▸ hv : word g b.2 ∈ B.chosen R m J)).le
  refine le_trans ?_ (g.public_nn ..)
  apply le_of_eq
  apply sum_eq_zero
  intro b hb
  have hw := (mem_times.mp hb).2
  change word g b.2 = i at hw
  simp only [tariff,hw,ite_eq_right hv,zero_mul]

end Brief
end
end R67.Era.Season.Scene
