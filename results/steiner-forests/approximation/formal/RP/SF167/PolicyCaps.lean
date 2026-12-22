import RP.SF167.SiteTypes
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


def trunk (J : Finset V) := support F a.paths (R.names J)
def counts (J : Finset V) (i : Mask D) := profile g F (B.trunk R J) T i
def style (primary : Bool) (run : Finset V → Bool) (J : Finset V) : Mode :=
  if primary then (if run J then .first else .empty) else .lists
def offerRate (m : Mode) (J : Finset V) (i : Mask D) :=
  (B.counts R J i).rate (B.kind i) (B.state i) (B.s i) (Pricing.fraction g P h i) m
def offerValue (m : Mode) (J : Finset V) (i : Mask D) :=
  (B.counts R J i).value (B.kind i) (B.state i) (B.s i) (Pricing.fraction g P h i) m
def band (J : Finset V) (U : Finset V) := classify g F (B.trunk R J) U
def income (m : Mode) (J U : Finset V) :=
  B.offerRate R m J (word g U) (B.band R J U)

def wanted (m : Mode) (J : Finset V) (i : Mask D) :=
  (B.counts R J i).want (B.kind i) (B.state i) (B.s i) (Pricing.fraction g P h i) m

def chosen (m : Mode) (J : Finset V) :=
  (g.labels P h).filter fun i => a.early i J ∧ B.wanted R m J i ∧ ∀ d ∈ R.names J,i d=0

theorem counts_valid (J : Finset V) (i : Mask D) : (B.counts R J i).valid := profile_good
theorem duration_eq (J : Finset V) (i : Mask D) :
    (B.counts R J i).total = g.publicTime P h i := profile_total a.clock _ _

theorem rate_total (hi : i ∈ g.labels P h) (J : Finset V) (m : Mode) :
    total (timesOf g T i) (fun b => B.income R m J b.2) = B.offerValue R m J i := by
  have he : total (timesOf g T i) (fun b => B.income R m J b.2) =
      total (timesOf g T i) (fun b => B.offerRate R m J i (B.band R J b.2)) :=
    total.eq fun b hb => congrArg (fun i => B.offerRate R m J i (B.band R J b.2))
      (mem_times.mp hb).2
  exact he.trans ((profile_sum (B.offerRate R m J i)).trans
    (Stats.sum_rate (B.counts_valid R J i) (B.amount hi).1))

theorem bounded (hi : word g U ∈ g.labels P h) (J : Finset V) (m : Mode) :
    0 ≤ B.income R m J U ∧ B.income R m J U ≤ Stats.allowance m (B.band R J U) :=
  Stats.rate_bound (B.counts_valid R J _) (B.amount hi).1 (B.amount hi).2

theorem as_first (hx : B.wanted R .first J i) :
    B.kind i = .priority ∧ i ∈ B.menu.enabled ∧ Pricing.priority g P h i=true ∧
    Pricing.fraction g P h i < B.s i := by
  have he := Stats.first_active (B.counts_valid R J i) hx
  have hh := Bool.and_eq_true_iff.mp he.1
  have hk := eq_of_beq hh.1
  exact ⟨hk,(B.present i).mp hh.2,by rw [← B.pref i,hk];rfl,he.2⟩

theorem chosen_ok (hi : i ∈ B.chosen R m J) :
    i ∈ B.menu.enabled ∧ (m = .first → Pricing.priority g P h i=true) ∧
    (m = .lists → i ∈ B.sets) ∧ m ≠ .empty := by
  have hw := (mem_filter.mp hi).2.2.1
  cases m
  · have hh := (B.isA i).mp hw
    exact ⟨(B.panel.optimal A).1 hh,by simp,fun _ => hh,by simp⟩
  · have he := B.as_first R hw
    exact ⟨he.2.1,fun _ => he.2.2.1,by simp,by simp⟩
  exact False.elim hw

theorem price_total (hi : i ∈ B.chosen R m J) :
    B.offerValue R m J i + Stats.debit (Pricing.fraction g P h i) m*g.publicTime P h i ≤
      B.s i*g.publicTime P h i := by
  have h₁ := (mem_filter.mp hi).1
  have hx := Stats.value_bound (B.counts_valid R J i) (B.amount h₁).1
    (show (B.counts R J i).want (B.kind i) (B.state i) (B.s i) (Pricing.fraction g P h i) m from
      (mem_filter.mp hi).2.2.1)
  rw [B.duration_eq R] at hx
  exact hx

theorem cap_ok (hi : i ∈ B.chosen R m J) :
    p*B.offerValue R m J i ≤ g.publicTime P h i := by
  have h₁ := (mem_filter.mp hi).1
  have hx := Stats.active_bound (B.counts_valid R J i)
    (Pricing.exposure_fraction a.history h₁).1 (B.amount h₁).1 (B.amount h₁).2
    (show (B.counts R J i).want (B.kind i) (B.state i) (B.s i) (Pricing.fraction g P h i) m from
      (mem_filter.mp hi).2.2.1)
  rw [B.duration_eq R] at hx
  exact hx
end Brief
end
end R67.Era.Season.Scene
