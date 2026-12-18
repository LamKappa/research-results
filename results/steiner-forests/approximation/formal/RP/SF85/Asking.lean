import RP.SF85.Discounts
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)


def face (i : Mask D) := v.dial.price i
def flag (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :=
  decide (1 < g.x P h i)
def piece (w : Family a) (r : Era V E) (U : Finset V) :=
  v.fund v.rule r U+v.entitled w v.rule (word g U)*s₀ (word g U)
def ratioPay (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (r : Era V E) (i : Mask D) :=
  Rates.income (flag g P h i) (amount2 g P F r i) (amount3 g P F T r i)

theorem pieces (w : Family a) (r : Era V E) (U : Finset V) :
    v.cashAt w r U=v.net r U+v.piece w r U := by rw [v.equivalent,add_assoc];rfl

theorem faced (hi : i ∈ g.labels P h) :
    (v.face i).a = s₀ i ∧ (v.face i).b=s₀ i ∧ (v.face i).d=offset g P h i ∧
    (v.face i).pr=flag g P h i ∧ (v.face i).D=v.charged i ∧
    (v.face i).mixed (v.result i) :=
  ⟨rfl,rfl,rfl,rfl,(v.sound.matches hi).1,(v.sound.answer hi).1.2.2.2⟩

theorem raised (hi : i ∈ g.labels P h) {m n : ℕ} (hm : m+n≤2) :
    (v.face i).ask m n ≤ (v.face i).paysTwo (v.result i) (Rates.share (flag g P h i) m n) ∧
    (v.face i).ask m n ≤ (v.face i).back (v.result i) := by
  have hx := (v.faced hi).2.2.2.2.2.2.1 m (List.mem_range.mpr (by omega)) n
    (List.mem_range.mpr (by omega))
  exact le_min_iff.mp hx

theorem without_addition (hi : i ∈ g.labels P h) {m : ℕ} (hm : m≤2)
    (h₀ : 0<m) (hx : g.x P h i≤1) :
    (v.face i).weak m ≤ (v.face i).paysTwo (v.result i) (Rates.rho 5 m) ∧
    (v.face i).weak m ≤ (v.face i).back (v.result i) := by
  have hh : (v.face i).pr=false := decide_eq_false hx.not_gt
  have h' := (v.faced hi).2.2.2.2.2.2.2.1 hh m (by simp;omega)
  exact le_min_iff.mp h'

theorem three_high (hi : i ∈ g.labels P h) {m : ℕ} (hm : m≤3) :
    (v.face i).large m ≤ (v.face i).paysThree (v.result i) m ∧
    (v.face i).shifted m ≤ (v.face i).paysThree (v.result i) m :=
  max_le_iff.mp ((v.faced hi).2.2.2.2.2.2.2.2 m (List.mem_range.mpr (by omega)))

include v in
theorem side_payment (hi : i ∈ g.labels P h) (m n : ℕ) :
    Rates.gain (s₀ i) (Rates.income (flag g P h i) m n) ≤ (1-Rates.Q)*p := by
  have h₀ := (v.prices _ hi).2
  have h₁ : Rates.gain (s₀ i) (Rates.income (flag g P h i) m n) ≤
      Rates.gain Rates.J (Rates.income (flag g P h i) m n) := Rates.gincome h₀ _
  refine h₁.trans ?_
  have h₂ : Rates.income (flag g P h i) m n ≤ Rates.b₂/2+Rates.b₃+Rates.b₄ := by
    unfold Rates.income
    have hw : Rates.b₄ /2^(2-m) ≤ Rates.b₄ :=
      div_le_self (by norm_num [Rates.b₄]) (one_le_pow₀ (by norm_num))
    split_ifs <;> norm_num [Rates.b₂,Rates.b₃,Rates.b₄] at hw ⊢ <;> linarith only [hw]
  apply le_trans _ Rates.extra.2.2.2.2.2.2.2.2.1
  rw [mul_comm Rates.J]
  exact mul_le_mul_of_nonneg_right (max_le (by norm_num [Rates.b₂,Rates.b₃,Rates.b₄])
    (le_trans (sub_le_self _ (by norm_num [Rates.χ])) h₂)) Rates.Jpos.le

end Board
end Scene
end Season
end Era
end
end R85
