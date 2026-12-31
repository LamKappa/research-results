import RP.SF165.Ledger.SplitPrice
import RP.SF165.Ledger.Estate

/-! On a real/absent complementary pair, the entire hidden row receives
the supplement. Its upper bound already counts every encounter. -/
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


omit tune [DecidableEq D] in
theorem partner_twice (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V)
    (i : Mask D) : partner g P F T J (partner g P F T J i) = i := by
  rw [partner,partner,add_assoc,Binary.twice,add_zero]

omit tune [DecidableEq D] in
theorem partnership (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V)
    (i : Mask D) : i + partner g P F T J i = finalMask g P F T J := by
  rw [partner,←add_assoc,Binary.twice,zero_add]

def change (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (J : Finset V) (c : Card D) (i : Mask D) :=
  if routeB a R L s₀ J c i then -face g P F h T i else
    if reverseB a R L s₀ J c i then face g P F h T i else 0

theorem reverse_recipient (he : reverseB a R L s₀ J c i) : openBill a R L J c i := by
  have ht := he.2
  rwa [partner_twice] at ht

theorem no_reverse (he : routeB a R L s₀ J c i) : ¬reverseB a R L s₀ J c i :=
  fun hh => (reverse_recipient hh).2.2.2 he.1.2.2.2.1

theorem paired_change (hr : routeB a R L s₀ J c i) :
    change a R L s₀ J c i + change a R L s₀ J c (partner g P F T J i) =
    face g P F h T (partner g P F T J i)-face g P F h T i := by
  have hn := no_reverse hr
  unfold reverseB at hn
  rw [change,ite_eq_left hr,change,ite_eq_right hn,reverseB,partner_twice,ite_eq_left hr]
  ring

theorem charged_only (he : i ∉ otherBasic a J) : change a R L s₀ J c i=0 := by
  have h₀ : ¬routeB a R L s₀ J c i := fun h => he h.1.1
  have h₁ : ¬reverseB a R L s₀ J c i := fun h => he (reverse_recipient h).1
  rw [change,ite_eq_right h₀,ite_eq_right h₁]

theorem pairs_account (i : Mask D) :
    change a R L s₀ J c i+change a R L s₀ J c (partner g P F T J i) ≤
      if i ∈ otherBasic a J then skew a J i else 0 := by
  by_cases hf : routeB a R L s₀ J c i
  · have h₀ : i + finalMask g P F T J ∈ otherBasic a J := hf.2.1
    rw [paired_change hf,ite_eq_left hf.1.1,skew,ite_eq_left h₀,abs_sub_comm]
    exact le_abs_self _
  by_cases hr : reverseB a R L s₀ J c i
  · have hm := paired_change (i:=partner g P F T J i) hr
    rw [partner_twice] at hm
    rw [add_comm,hm,ite_eq_left (reverse_recipient hr).1,skew]
    have hh : partner g P F T J i ∈ otherBasic a J := hr.1.1
    unfold partner at hh
    rw [ite_eq_left hh]
    exact le_abs_self _
  have hh : ¬reverseB a R L s₀ J c (partner g P F T J i) := by
    unfold reverseB
    rwa [partner_twice]
  have ht : ¬routeB a R L s₀ J c (partner g P F T J i) := hr
  rw [change,ite_eq_right hf,ite_eq_right hr,change,ite_eq_right ht,ite_eq_right hh,zero_add]
  unfold skew
  split_ifs <;> first | exact le_rfl | exact abs_nonneg _

theorem changes (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (J : Finset V) (c : Card D) :
    2*(∑ i ∈ otherBasic a J,change a R L s₀ J c i) ≤ skewSum a J := by
  have ht := sum_le_sum (s:=univ) fun i _ =>
    pairs_account (a:=a) (J:=J) (R:=R) (L:=L) (s₀:=s₀) (c:=c) i
  have he := sum_equiv (Equiv.addRight (finalMask g P F T J))
    (s:=univ) (t:=univ) (f:=fun i => change a R L s₀ J c (partner g P F T J i))
    (g:=change a R L s₀ J c) (by simp) (fun _ _ => rfl)
  rw [sum_add_distrib,he,←two_mul,←sum_filter,filter_mem_eq_inter,univ_inter] at ht
  have hv : (∑ i ∈ otherBasic a J,change a R L s₀ J c i) =
      ∑ i,change a R L s₀ J c i :=
    sum_subset (subset_univ _) fun _ _ hn => charged_only hn
  rw [hv]
  exact ht

end
end R65.Ledger
