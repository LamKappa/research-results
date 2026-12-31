import RP.SF165.Ledger.Channels
import RP.SF165.Ledger.SplitPrice
import RP.SF165.Ledger.CleanNames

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

open R67.Guard (clip clip_eq)
open Supply.Pins.Measurement (uses core)
variable {B : Finset (Mask D)} {H : Mask D}

variable {c : Card D} {sp ask : Finset (Mask D)} {o' : Occ V E}

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more no_one_time)
open Supply.Bias (faithful_basic)
variable {A : Finset (Finset V)}

namespace Channel

variable {A₀ : Finset (Occ V E)} {p₀ : Channel} {x v : Occ V E → ℚ}

omit tune [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D] in
theorem line_sum (A₀ : Finset (Occ V E)) (x v : Occ V E → ℚ) (p : Channel) :
    total A₀ (fun o => p.line (x o) (v o)) =
      total A₀ x*p.first + total A₀ (fun o => x o*v o)*(p.second-p.first) -
      total A₀ (fun _ => p.base) -
      (total A₀ v-total A₀ (fun o => x o*v o))*(p.high-p.base) := by
  have he := total.eq (A:=A₀) (f:=fun o => p.line (x o) (v o))
    (j':=fun o => p.first*x o + (p.second-p.first)*(x o*v o) - p.base -
      (p.high-p.base)*(v o-x o*v o)) (fun _ _ => by unfold line;ring)
  rw [he,total.sub,total.sub,total.add,total.scale,total.scale,total.scale,total.sub]
  ring

omit [DecidableEq D] in
theorem time (a : Season.Scene g P F h Y T) (hp : p₀.Sound)
    (hi : i ∈ g.labels P h)
    (hh : Pricing.priority g P h i=true → avoids i (finalMask g P F T J)) :
    total (timesOf g T i) (fun o => p₀.line (normalWeight g P F T J o) (multiple g F o)) ≤
      p₀.due (Pricing.fraction g P h i) (freq g P F h T i)*g.publicTime P h i := by
  rw [line_sum,total.amount a.clock]
  have he : total (timesOf g T i) (multiple g F) = freq g P F h T i*g.publicTime P h i :=
    (on_total a hi).2.2.1.symm
  rw [he]
  refine Channel.price hp (ordinary_cap (J:=J) a hi hh) ?_ ?_ (g.public_nn ..)
  · apply total.le
    intro o _
    exact mul_le_of_le_one_right (normal_nn ..).1 (by unfold multiple;split <;> norm_num)
  rw [←he]
  apply total.le
  intro o _
  exact mul_le_of_le_one_left (by unfold multiple;split <;> norm_num) (normal_nn ..).2

end Channel

variable {p₀ : Channel}

structure Fits (p : Channel) (a : Season.Scene g P F h Y T) (R : Finset D)
    (L : Supply.ListOf D) (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action)
    (J : Finset V) (c : Card D) (i : Mask D) : Prop where
  sound : p.Sound
  base : p.base ≤ (stage a z J).rho
  high : p.high ≤ Rate.psi (s₀ i) (stage a z J)
  first : stipend a R L s₀ z J c i True=p.first-p.base
  second : stipend a R L s₀ z J c i False=p.second-p.base

theorem observed (hp : Fits p₀ a R L s₀ z J c i)
    (W : Model a R L s₀ τ z J c)
    (hi : i ∈ otherBasic a J) (hn : ¬exceptions g P F h T L J i)
    (hx : ¬c.inside (clip R i)) (ho : o ∈ timesOf g T i) :
    amount a R L s₀ z J c o - luck a R s₀ z J c o ≤
      p₀.line (normalWeight g P F T J o) (multiple g F o) := by
  have hb := W.funds.outer _ hi hx _ ho
  have hv := (mem_times.mp ho).2
  have h₀ : normalWeight g P F T J o=0 ∨ normalWeight g P F T J o=1 := by
    unfold normalWeight
    split <;> simp
  have h₁ : multiple g F o=0 ∨ multiple g F o=1 := by unfold multiple;split <;> simp
  refine Channel.piece h₀ h₁ ?_ ?_ ?_ (hp.base.trans hb.1) ?_
  · intro ht hw
    have he : Era.weight g F o=1 := by simpa [multiple] using hw
    have hz : ¬ cheap g P F T o.1 J i := by simpa [normalWeight,hv] using ht
    simp only [amount,offerAt,hv,ite_eq_right (mem_erase.mp hi).1,ite_eq_right hn,
      ite_eq_right hz,ite_eq_right hx,he,eq_self,hp.first]
  · intro ht hw
    have he : Era.weight g F o≠1 := by simpa [multiple] using hw
    have hz : ¬ cheap g P F T o.1 J i := by simpa [normalWeight,hv] using ht
    simp only [amount,offerAt,hv,ite_eq_right (mem_erase.mp hi).1,ite_eq_right hn,
      ite_eq_right hz,ite_eq_right hx,he,hp.second]
  · intro ht
    have hz : cheap g P F T o.1 J i := by simpa [normalWeight,hv] using ht
    simp only [amount,offerAt,hv,ite_eq_right (mem_erase.mp hi).1,ite_eq_right hn,ite_eq_left hz]
  intro hw
  exact hp.high.trans (hb.2 (by simpa [multiple] using hw))

theorem earned (hp : Fits p₀ a R L s₀ z J c i)
    (W : Model a R L s₀ τ z J c)
    (HJ : Rebate.Hold g P F h T J) (HP : Rebate.Fav g P F h T J)
    (hi : i ∈ otherBasic a J) (hn : ¬exceptions g P F h T L J i)
    (hx : ¬c.inside (clip R i)) :
    total (timesOf g T i) (amount a R L s₀ z J c) -
      total (timesOf g T i) (luck a R s₀ z J c) ≤
    p₀.due (Pricing.fraction g P h i) (freq g P F h T i)*g.publicTime P h i := by
  have h₀ := (mem_filter.mp (mem_erase.mp hi).2).1
  rw [←total.sub]
  exact le_trans (total.le fun _ ho => observed hp W hi hn hx ho)
    (Channel.time a hp.sound h₀ (pure_avoids a.clock a.history HJ HP h₀ (mem_erase.mp hi).1))

end
end R65.Ledger
