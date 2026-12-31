import RP.SF165.Ledger.Occurring
import RP.SF165.Ledger.Invoice
import RP.SF165.Ledger.Matching
import RP.SF165.Ledger.Gather

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U J K C : Finset V} {i j : Mask D} {d : D} {e : E}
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

open R67.Guard (clip clip_eq)
open Supply.Pins.Measurement (uses core)
variable {B : Finset (Mask D)} {H : Mask D}

variable {c : Card D} {sp ask : Finset (Mask D)} {o' : Occ V E}

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more no_one_time)
open Supply.Bias (faithful_basic)
variable {A : Finset (Finset V)}

open Supply.Bias (specials unitPay face benchmark skew skewSum)
variable (HJ : Rebate.Hold g P F h T J) (HP : Rebate.Fav g P F h T J)
   (W : Model a R L s₀ τ z J c)

variable [Fintype E] [QCode D] [QCode E] [QCode V] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)


def rhs (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Card D)
    (i : Mask D) :=
  invoice (kind g P h s₀ i) (s₀ i) (Pricing.fraction g P h i) (freq g P F h T i)
    (earns g P h s₀ z i) (stage a z J)*g.publicTime P h i +
      (stage a z J).lam*change a R L s₀ J c i

include HJ M
theorem unspoken (R : Finset D) (c : Card D) (hi : i ∈ otherBasic a J) (ht : ¬a.edgeLabel i) :
    ∃ p, Fits p a R L s₀ z J c i ∧
     p.due (Pricing.fraction g P h i) (freq g P F h T i)*g.publicTime P h i ≤ rhs a R L s₀ z J c i := by
  let x := if reverseB a R L s₀ J c i then (stage a z J).lam else 0
  have hx : 0≤x := by unfold x;split;exact (M.bounds J).lam;exact le_rfl
  have h₀ := (mem_filter.mp (mem_erase.mp hi).2).1
  have hs := (M.prices _ h₀).1
  let p := Channel.held (stage a z J) (s₀ i) x
  have hv : Fits p a R L s₀ z J c i :=
    ⟨Channel.muted (M.permit HJ) hs hx,le_rfl,le_rfl,
      by simp only [stipend,ite_eq_left ht];rfl, by simp only [stipend,ite_eq_left ht];rfl⟩
  refine ⟨p,hv,?_⟩
  have hr : ¬routeB a R L s₀ J c i := fun h => ht h.1.2.2.2.1
  rw [rhs,(never_true a h₀ ht).1]
  let y := g.publicTime P h i
  have he := Channel.silent_quote (k:=kind g P h s₀ i) (v:=earns g P h s₀ z i)
    (P:=stage a z J) (s:=s₀ i) (x:=x) (M.terms.money _ h₀).valid.2.2.2.2
  have hq : x*Pricing.fraction g P h i*y = (stage a z J).lam*change a R L s₀ J c i := by
    rw [change,ite_eq_right hr,mute_face a h₀ ht]
    unfold x y
    split <;> ring
  rw [←hq,←add_mul]
  exact mul_le_mul_of_nonneg_right he (g.public_nn ..)

theorem spoken_cap (R : Finset D) (c : Card D) (hi : i ∈ otherBasic a J)
    (ht : a.edgeLabel i) (hk : kind g P h s₀ i = .capOrd) :
    ∃ p, Fits p a R L s₀ z J c i ∧
     p.due (Pricing.fraction g P h i) (freq g P F h T i)*g.publicTime P h i ≤ rhs a R L s₀ z J c i := by
  have h₀ := (mem_filter.mp (mem_erase.mp hi).2).1
  have hs := (M.prices _ h₀).1
  have hf := (M.permit HJ).floors hs
  have h₁ := (M.bounds J).rho
  have hv : Fits (Channel.cap (stage a z J)) a R L s₀ z J c i :=
    ⟨Channel.ordinary (M.permit HJ),h₁,h₁.trans hf.2,
      by simp only [stipend,ht,not_true_eq_false,ite_false,hk,ite_true,Channel.cap,sub_zero,add_zero],
      by simp only [stipend,ht,not_true_eq_false,ite_false,hk,ite_true,Channel.cap,sub_zero]⟩
  refine ⟨_,hv,?_⟩
  have hr : ¬routeB a R L s₀ J c i := fun h => h.1.2.2.2.2 hk
  have hu : ¬reverseB a R L s₀ J c i := fun h => (reverse_recipient h).2.2.2 ht
  have hq := (M.terms.money _ h₀).valid.2.2.2.2 (by rw [hk];rfl)
  rw [rhs,change,ite_eq_right hr,ite_eq_right hu,hk,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (Channel.high_quote hq (on_total a h₀).2.1) (g.public_nn ..)

end
end R65.Ledger
