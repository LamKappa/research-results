import RP.SF165.Supply.Call
import RP.SF165.Supply.Counter

/-! A row receives either its own selected gross amount (less the fixed
other-name allowance) or its actual transport and remaining real crossings.
Complementary charges and exceptions are accounted on the same record. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R67.Era (count parent_part)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)

variable {a : Batch g P F h Y T s b full H}

def Elsewhere (c : Scene g P F h Y T) (J : Finset V) (w : Occ V E → ℚ) :=
  ∀ o ∈ book g T,c.early (letter g o) J ∨ stranded c J o → w o=0

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem Elsewhere.known {w : Occ V E → ℚ}
    (hn : ∀ o ∈ book g T,¬c.known (letter g o) → w o=0) :
    Elsewhere c J w := by
  intro o ho he
  apply hn o ho
  have he' : foreign c J (letter g o) := he.elim pure_lost (fun h => h.1)
  exact fun ht => he'.2 (ht _ he'.1)

structure Credit (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (a : Batch g P F h Y T s b full H) (p : a.State) (I : Finset (Mask D)) : Prop
    extends Call c J R a where
  sub : I ⊆ a.entries
  agree : a.Consistent p I

namespace Credit
variable {p : a.State} (u : Credit c J R a p I)
include u

def value (_u : Credit c J R a p I) (o : Occ V E) := a.cashAt p I o+extra c J R H o
def amount (i : Mask D) := total (timesOf g T i) u.value + a.wages I i

theorem floor (hi : i ∈ a.entries) :
    dues c R s full i + Batch.margin g P h full i ≤ a.unit i*g.publicTime P h i := by
  have hq := (rates c a.market (a.publicRow hi) (u.mode _ hi)).2.2
  simp only [Batch.unit,u.choice,hi,true_and]
  exact hq

theorem wages_nn (i : Mask D) : 0 ≤ a.wages I i := by
  unfold Batch.wages
  split
  next hi =>
    exact (u.nonnegative (u.sub hi)).trans (le_sub_iff_add_le.mpr (u.floor (u.sub hi)))
  exact le_rfl

theorem value_nn (o : Occ V E) : 0 ≤ u.value o :=
  add_nonneg (a.cashAt_nn ..) (extra_nn ..)

theorem amount_nn (i : Mask D) : 0 ≤ u.amount i :=
  add_nonneg (total.nn fun _ _ => u.value_nn _) (u.wages_nn _)

theorem idle (o : Occ V E) : (a.idle p I o.2:ℚ) ≤ u.value o :=
  (a.alone ..).trans (le_add_of_nonneg_right (extra_nn ..))

theorem limit (ho : o ∈ book g T) (he : foreign c J (letter g o))
    (hx : ¬(avoids g R o.2 ∧ avoids g H o.2)) : 2 ≤ u.value o :=
  le_add_of_nonneg_of_le (a.cashAt_nn ..) (extra_pay ho he hx)

theorem total_permitted (ho : o ∈ book g T)
    (hi : letter g o ∈ a.entries) (hn : letter g o ∉ I) :
    a.slope o.2/Cfg.phys ≤ u.value o := by
  by_cases hp : 0<a.slope o.2
  · by_cases hx : avoids g R o.2
    · exact ((a.covered p u.sub u.agree ho hi hn (u.eligible ho hi hx hp)).trans
        (a.real_le ..)).trans (le_add_of_nonneg_right (extra_nn ..))
    have hz := (charge_ok c a.market (a.eligible.trans a.law.listed) u.mode o.2).2
    rw [←u.charging] at hz
    exact (div_le_iff₀ phys_pos).mpr (hz.trans (phys_half.symm.le.trans
      (mul_le_mul_of_nonneg_right
        (u.limit ho (pure_lost (u.early _ hi)) (fun h => hx h.1)) phys_pos.le)))
  exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) phys_pos.le).trans (u.value_nn ..)

theorem supported (hi : i ∈ a.entries) : dues c R s full i ≤ u.amount i := by
  by_cases hn : i ∈ I
  · apply le_add_of_nonneg_of_le (total.nn fun _ _ => u.value_nn _)
    rw [Batch.wages,ite_eq_left hn]
    exact le_sub_iff_add_le.mpr (u.floor hi)
  rw [←u.whole hi]
  apply le_add_of_le_of_nonneg _ (u.wages_nn _)
  apply total.le
  intro o ho
  have ht := mem_times.mp ho
  exact u.total_permitted ht.1 (ht.2.symm ▸ hi) (ht.2.symm ▸ hn)

theorem summed :
    (∑ i ∈ g.labels P h, u.amount i) ≤ a.income p I+total (book g T) (extra c J R H) := by
  have hx (i) : u.amount i=a.cashFor p I i + total (timesOf g T i) (extra c J R H) := by
    unfold amount value Batch.cashFor
    rw [total.add,add_right_comm]
  simp only [hx,sum_add_distrib]
  rw [←total.split c.clock]
  exact add_le_add (a.cash_le p u.sub u.preference) le_rfl

theorem priority_one (h₀ : full=false) (ho : o ∈ book g T)
    (he : foreign c J (letter g o)) (hn : letter g o ∉ I)
    (hw : weight g (tree g P F J) o = 1) : 1 ≤ u.value o := by
  by_cases hx : avoids g R o.2 ∧ avoids g H o.2
  · exact (a.reimbursed p u.sub h₀ (u.printed h₀) (u.free _ hx.1) hx.2.silent ho
      (u.owner.symm ▸ hw) hn).trans (le_add_of_nonneg_right (extra_nn ..))
  exact (show (1:ℚ) ≤ 2 by norm_num).trans (u.limit ho he hx)

theorem pay_single (h₀ : full=false) (hi : c.early i J) (hn : i ∉ I) :
    (span c R i).single ≤ u.amount i := by
  rw [span_one]
  apply le_add_of_le_of_nonneg _ (u.wages_nn _)
  apply total.le
  intro o ho
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  split
  next hw =>
    have ht := at_book.mp hb
    have he : c.early (letter g o) J := hl.symm ▸ hi
    have hq := same_width c ht.1 ht.2 he.1 (hw.le.trans (by decide))
    exact u.priority_one h₀ hb (pure_lost he) (hl.symm ▸ hn) (hq.trans hw)
  exact u.value_nn _

theorem ledger (w : Occ V E → ℚ) (v : Mask D → ℚ)
    (hw : Elsewhere c J w) (h₀ : ∀ o ∈ book g T,w o ≤ (a.idle p I o.2:ℚ))
    (hv : ∀ i ∈ young c J,v i ≤ u.amount i) :
    total (book g T) w + (if full then 0 else slack c J) + (∑ i ∈ young c J,v i) ≤
      a.income p I + total (book g T) (extra c J R H) := by
  let wait := fun o => if full then 0 else waiting c J o
  have he : total (book g T) wait=(if full then 0 else slack c J) := by
    cases full
    · rfl
    simp [wait,total]
  rw [←he,←total.add,total.split c.clock,young,sum_filter,←sum_add_distrib]
  apply le_trans _ u.summed
  apply sum_le_sum
  intro i hi
  by_cases hE : c.early i J
  · rw [ite_eq_left hE]
    have hz : total (timesOf g T i) (fun o => w o+wait o)=0 := by
      apply sum_eq_zero
      intro o ho
      have ht := mem_times.mp ho
      have hy : c.early (letter g o) J := ht.2.symm ▸ hE
      have h' : ¬stranded c J o := by
        intro he
        have h₁ := he.2.1
        rw [hy.1,card_singleton] at h₁
        exact lt_irrefl _ h₁
      simp [hw _ ht.1 (.inl hy),wait,waiting,h']
    rw [hz,zero_add]
    exact hv i (mem_filter.mpr ⟨hi,hE⟩)
  rw [ite_eq_right hE,add_zero]
  apply le_add_of_le_of_nonneg _ (u.wages_nn _)
  apply total.le
  intro o ho
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  have h₁ := (h₀ o hb).trans (u.idle o)
  by_cases hf : full=true
  · simpa [wait,hf] using h₁
  by_cases hx : stranded c J o
  · have hn : letter g o ∉ I := fun h => hE (hl ▸ u.early _ (u.sub h))
    have hh := u.priority_one (Bool.eq_false_iff.mpr hf) hb hx.1 hn hx.2.2
    simpa [wait,hf,waiting,hx,hw _ hb (.inr hx)] using hh
  simpa [wait,hf,waiting,hx] using h₁

end Credit
end
end R65.Supply.Pins
