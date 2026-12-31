import RP.SF165.Ledger.CleanNames
import RP.SF165.Ledger.Profit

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

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more no_one_time)
variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)


def uniform (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (J : Finset V) (o : Occ V E) :=
  if letter g o = finalMask g P F T J then finalRate a z J
  else finalRate a z J/2*normalWeight g P F T J o

omit [Fintype E] [QCode D] [QCode V] [QCode E] [DecidableEq D] in
theorem full_rate (ho : letter g o=finalMask g P F T J) :
    uniform a z J o = finalRate a z J := ite_eq_left ho

omit [Fintype E] [QCode D] [QCode V] [QCode E] [DecidableEq D] in
theorem same_mark (hf : 0 ≤ finalRate a z J) (hu : normalWeight g P F T J o=1) :
    finalRate a z J/2 ≤ uniform a z J o := by
  rw [uniform,hu]
  split <;> linarith only [hf]

omit [Fintype E] [QCode D] [QCode V] [QCode E] [DecidableEq D] in
theorem factorized {X : Finset (Finset V)} (hX : X ⊆ g.active r.old)
    (hf : 0 ≤ finalRate a z J) (hx : Rebate.Short g X (finalMask g P F T J))
    (hj : Rebate.Hold g P F h T J) :
    finalRate a z J ≤ ∑ U ∈ X,uniform a z J ⟨r,U⟩ := by
  obtain ⟨d,hd⟩ := last_named (Rebate.last a.clock hj)
  have ht := card_pos.mpr (has_family hx (fun h => hd (congrFun h d)))
  rcases (show 1≤X.card from ht).eq_or_lt with h|h
  · obtain ⟨U,hU⟩ := card_eq_one.mp h.symm
    have hk := hx.1
    rw [hU,sum_singleton] at hk ⊢
    exact le_of_eq (full_rate (o:=⟨r,U⟩) hk).symm
  have hw := sum_le_sum (s:=X) fun U hu => same_mark hf (short_weight hX hx hu)
  rw [sum_const,nsmul_eq_mul] at hw
  have he : (2:ℚ) ≤ X.card := by exact_mod_cast (show 2≤X.card from h)
  linarith only [hw,mul_le_mul_of_nonneg_right he hf]

omit [Fintype E] [QCode D] [QCode V] [QCode E] [DecidableEq D] in
theorem uniform_avg (hi : i ∈ otherBasic a J) :
    total (timesOf g T i) (uniform a z J) =
      ((Cfg.a+adj a z J)/2) * total (timesOf g T i) (normalWeight g P F T J) := by
  rw [←total.scale]
  apply total.eq
  intro o ho
  rw [uniform,ite_eq_right]
  · rfl
  exact fun h => (mem_erase.mp hi).1 ((mem_times.mp ho).2.symm.trans h)

namespace Round
include M

theorem zero_saved (hy : (stage a z J).y = 0) :
    total (Era.book g T) (specialPay a z J)=0 := by
  have ht := M.bounds J
  have hu : saved (stage a z J)=0 := by
    unfold saved
    linarith only [hy,ht.z,ht.U,ht.ell,ht.rest_bound]
  simp only [specialPay,hu,ite_self,total,zero_mul,sum_const_zero]

theorem plain_ok (hj : Rebate.Hold g P F h T J) (N : Registers a)
    (hx : (∑ i ∈ a.pureWords J,debit a L s₀ z J (uniform a z J) i)+
      total (Era.book g T) (specialPay a z J) ≤
      (stage a z J).y*limitPrice a J (N.names J) s₀ L τ z) :
    Day a (N.names J) L s₀ τ z J (uniform a z J) := by
  have hf := (M.head_price hj).1
  refine ⟨?_,fun _ _ _ ho => (full_rate ho).ge,fun hn => (hn hj).elim,?_,?_,hx⟩
  · intro o _ _
    unfold uniform
    split
    · exact hf
    exact mul_nonneg (div_nonneg hf (by norm_num)) (normal_nn ..).1
  · rintro r _ U _ _ _ _ ⟨d,hd,he⟩
    have hh := same_mark hf (marked_weight (r:=r) hd he)
    linarith only [hh,hf]
  exact fun _ _ _ _ hX _ hh => factorized hX hf hh hj

end Round
end
end R65.Ledger
