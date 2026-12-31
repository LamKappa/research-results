import RP.SF167.FullMixture
import RP.SF167.MaskRules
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


def singleTime (g : Net V E D) (F : Finset E) (T : Finset (Era V E)) (i : Mask D) :=
  total (timesOf g T i) (fun b => if weight g F b=1 then 1 else 0)
def difference (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (i : Mask D) :=
  g.publicTime P h i - 2*singleTime g F T i - Pricing.fraction g P h i*g.publicTime P h i
def biasBonus (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (i : Mask D) :=
  max 0 (difference g P F h T i)/2
def otherBasic (a : Scene g P F h Y T) (J : Finset V) :=
  (a.pureWords J).erase (finalMask g P F T J)
def forced (a : Scene g P F h Y T) (J : Finset V) :=
  (a.pureWords J).filter fun i =>
    i=finalMask g P F T J ∨ 0 < difference g P F h T i
def start (B : Brief a cfg A) (J : Finset V) (i : Mask D) :=
  if ht : ∃ d ∈ a.pivot J,i d ≠ 0 then ht.choose else B.firstName i
def activate (J : Finset V) (go : Bool) :=
  (young a J).filter fun i =>
    go=true ∧ 0 < B.activation R J i ∧ (∀ d ∈ R.names J,i d=0)
def singleMask (J : Finset V) (go : Bool) (u : Mask D) :=
  Readout.choose (a.pivot J) (forced a J) (B.start J)
    (Readout.portion (B.activate R J go) B.firstName) u
def contracted (J : Finset V) (go : Bool) (u : Mask D) :=
  Net.support F a.paths (B.singleMask R J go u)

theorem name_active (hi : i ∈ a.pureWords J) :
    B.start J i ∈ a.pivot J ∧ i (B.start J i) ≠ 0 := by
  have h₁ := (mem_filter.mp hi).2
  have hh := a.pivots h₁.1.1 (show J ∈ owners g P F i by rw [h₁.2];simp)
  rw [start,dite_eq_left hh]
  exact hh.choose_spec

include a in
omit [Fintype E] [DecidableEq D] in
theorem signal_pr (hi : 0 < difference g P F h T i) : Pricing.priority g P h i=true := by
  have hv : i ∈ g.labels P h := by
    have hn : 0 ≤ singleTime g F T i := total.nn fun _ _ => by split <;> norm_num
    by_contra he
    have h0 := le_antisymm (le_of_not_gt fun hz => he (Net.exposure_iff.mp hz)) (g.public_nn ..)
    rw [difference,h0,mul_zero] at hi
    linarith only [hn,hi]
  by_contra hq
  have hf := (Pricing.exposure_fraction a.history hv).2.2 (Bool.eq_false_iff.mpr hq)
  have hn : 0 ≤ singleTime g F T i := total.nn fun _ _ => by split <;> norm_num
  rw [difference,hf,one_mul] at hi
  linarith only [hn,hi]

theorem activation_ok {go : Bool} (hi : i ∈ B.activate R J go) :
    i ∈ B.menu.enabled ∧ Pricing.priority g P h i = true ∧ i (B.firstName i) ≠ 0 := by
  have hq := (mem_filter.mp hi).2.2.1
  have ht : Price.flexible (B.kind i) (B.state i) = true := by
    by_contra hn
    rw [activation,Stats.active,ite_eq_right hn] at hq
    exact (lt_irrefl _ hq).elim
  obtain ⟨hk,hh⟩ := Bool.and_eq_true_iff.mp ht
  have he := (B.present i).mp hh
  exact ⟨he,by rw [←B.pref,eq_of_beq hk];rfl,B.law.marks _ he center⟩

omit [Fintype E] [DecidableEq D] in
theorem bright (h₀ : Pricing.priority g P h (finalMask g P F T J)=true)
    (hi : i ∈ forced a J) : Pricing.priority g P h i = true := by
  rcases (mem_filter.mp hi).2 with h|h
  · rw [h];exact h₀
  exact signal_pr (a:=a) h

omit [Fintype E] [DecidableEq D] in
theorem head_basic (hJ : chosenLast g P F h T J) :
    finalMask g P F T J ∈ a.pureWords J := by
  have hv := (qualified a.clock hJ).1
  have hm := a.pool_basic (pool_last hv)
  exact mem_filter.mpr ⟨hm.1,hm.2,last_private hv⟩

omit [Fintype E] [DecidableEq D] in
theorem live_first (hJ : chosenLast g P F h T J) :
    finalMask g P F T J ∈ forced a J := mem_filter.mpr ⟨head_basic hJ,.inl rfl⟩

theorem reads {go : Bool} (h₀ : Pricing.priority g P h (finalMask g P F T J)=true)
    (hi : i ∈ forced a J) (u : Mask D) : pair i (B.singleMask R J go u)=1 := by
  apply Readout.programmed hi (B.name_active (mem_filter.mp hi).1).2
  intro j hj hn
  have h₁ := (mem_filter.mp (mem_filter.mp hi).1).1
  have h₂ := (mem_filter.mp (mem_filter.mp hj).1).1
  by_contra he
  exact hn (Net.exclusive a.history h₂ h₁ ((Pricing.preferred a.history h₂).mp (bright h₀ hj))
    ((Pricing.preferred a.history h₁).mp (bright h₀ hi))
    (B.name_active (mem_filter.mp hj).1).2 he)
end Brief
end
end R67.Era.Season.Scene
