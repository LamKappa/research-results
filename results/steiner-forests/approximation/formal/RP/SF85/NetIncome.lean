import RP.SF85.ReturnSum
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


def net (v : Board a cfg s₀ τ) (_r : Era V E) (U : Finset V) :=
  (2*R85.u-p)*(g.width F (Net.tag U):ℚ)-2*R85.u +
    R85.J*v.rebateAt (Net.tag U) - s₀ (word g U)*v.part (word g U)

def revenue (v : Board a cfg s₀ τ) (c : Policy g P F T)
    (f : Era V E → Finset V → ℚ) (r : Era V E) (U : Finset V) :=
  v.net r U + v.fund c r U + f r U * s₀ (word g U)

def target (v : Board a cfg s₀ τ) :=
  g.Account P h (credit a) s₀ v.part

theorem breakdown :
    v.target=(∑ i ∈ g.labels P h,(s₀ i*v.part i)*g.publicTime P h i) -
     R85.J * (∑ i ∈ g.labels P h,v.part i*credit a i) := by
  rw [target,Net.Account,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem net_max :
    sumOver g T v.net+v.target ≤ (2*R85.u-p)*g.bill F-2*R85.u*g.volume h P := by
  let o : Era V E → Finset V → ℚ := fun _ _ => 1
  have he : sumOver g T o = g.volume h P := by
    simpa only [o,one_mul,Net.labels_sum a.history] using label_bill a.clock (fun _ => 1)
  have h2 := total_mul g T (2*R85.u) o
  rw [he] at h2
  simp only [o,mul_one] at h2
  have hw := residual_price a.clock a.history F
  have hc := label_bill a.clock (fun i => s₀ i*v.part i)
  have hv := mul_le_mul_of_nonneg_left v.whole_refund J_pos.le
  have hn : 0 ≤ 2*R85.u-p := by norm_num [R85.u,p]
  unfold net
  rw [total_sub,total_add,total_sub,total_mul,h2,total_mul,v.breakdown]
  linarith only [hv,mul_le_mul_of_nonneg_left hw hn,hc]

def Captures (v : Board a cfg s₀ τ) (c : Policy g P F T)
    (f : Era V E → Finset V → ℚ) :=
  ∃ A B,Grouped V cfg.b A ∧ Grouped V cfg.b B ∧
    sumOver g T (fun r U => f r U*s₀ (word g U)) ≤
      Rates.θ*yieldAt a c A s₀+(1-Rates.θ)*yieldAt a v.full B s₀

def allowedLoss := 4*ε+(4*periods+6)*tiny

theorem covered_total [Nonempty V] {c : Policy g P F T}
    {f : Era V E → Finset V → ℚ} (hc : v.Captures c f) :
    sumOver g T (v.revenue c f)+v.target ≤
      2*R85.u*(g.bill F-g.volume h P)+allowedLoss*g.bill F := by
  obtain ⟨A,B,ha,hb,h⟩ := hc
  have ht := v.sound_total ha hb c
  unfold revenue allowedLoss
  rw [total_add,total_add]
  unfold capPrice at ht
  linarith only [h,ht,v.net_max]

theorem payoff [Nonempty V] {c : Policy g P F T}
    {f : Era V E → Finset V → ℚ} {e : ℚ} (hc : v.Captures c f)
    (h₀ : k*Y ≤ sumOver g T (v.revenue c f)+e) :
    k*Y+v.target ≤ 2*R85.u*(g.bill F-g.volume h P)+allowedLoss*g.bill F+e :=
  (add_le_add h₀ le_rfl).trans (by linarith only [v.covered_total hc])

end Board
end Scene
end Season
end Era
end
end R85
