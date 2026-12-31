import RP.SF165.Ledger.Sole
import RP.SF165.Ledger.Origin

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


def flatUnit (g : Net V E D) (F : Finset E) (o : Occ V E) :=
  if Era.weight g F o ≤ 2 then (Era.weight g F o:ℚ) else 0

def flatPrice (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (i : Mask D) :=
  g.publicTime P h i + nonSingle g F T i - 2*more g F T i

def forIdle (a : Season.Scene g P F h Y T) (J : Finset V) (o : Occ V E) :=
  if letter g o ∈ a.pureWords J then flatUnit g F o else 0

omit [DecidableEq D] in
theorem flat_price (a : Season.Scene g P F h Y T) (i : Mask D) :
    total (timesOf g T i) (flatUnit g F) = flatPrice g P F h T i := by
  rw [flatPrice,←one_mul (g.publicTime P h i),←total.amount a.clock,
    more,nonSingle,←total.scale,←total.add,←total.sub]
  apply total.eq
  intro o ho
  have hp := width_positive a (mem_times.mp ho).1
  unfold flatUnit
  generalize Era.weight g F o = n at *
  rcases (show n=1 ∨ n=2 ∨ 2<n by omega) with h|h|h
  · rw [h];decide +kernel
  · rw [h];decide +kernel
  rw [ite_eq_right (not_le.mpr h),ite_eq_right (show n≠1 by omega),ite_eq_left h]
  decide +kernel

omit [DecidableEq D] in
theorem idle_total (a : Season.Scene g P F h Y T) (J : Finset V) :
    total (book g T) (forIdle a J) = ∑ i ∈ a.pureWords J,flatPrice g P F h T i := by
  have ht : a.pureWords J ⊆ g.labels P h := filter_subset ..
  rw [total.split a.clock,←inter_eq_right.mpr ht,←filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [←flat_price a]
  split
  next hi =>
    apply total.eq
    intro o ho
    rw [forIdle,(mem_times.mp ho).2,ite_eq_left hi]
  apply sum_eq_zero
  intro o ho
  rwa [forIdle,(mem_times.mp ho).2,ite_eq_right,zero_mul]

omit [DecidableEq D] in
theorem timely_pure (hi : i ∈ a.pureWords J) :
    J ∈ owners g P F i ∧ timely g P F T a.cap J i := by
  obtain ⟨_,hk,ho⟩ := mem_filter.mp hi
  have hp : J ∈ owners g P F i := ho.symm ▸ mem_singleton_self _
  exact ⟨hp,hk.1 _ hp⟩

omit [DecidableEq D] in
theorem idle_right (a : Season.Scene g P F h Y T) (J : Finset V) :
    timelyOnly a J (fun o => forIdle a J o+vacant a J o) ∧
    Held g (tree g P F J) T (fun o => forIdle a J o+vacant a J o) := by
  constructor
  · intro o ho hx
    change 0 < forIdle a J o + vacant a J o at hx
    by_cases ht : letter g o ∈ a.pureWords J
    · exact timely_pure ht
    rw [forIdle,ite_eq_right ht,zero_add] at hx
    exact vacant_timely a J _ ho hx
  intro o ho
  change forIdle a J o + vacant a J o ≤ _
  by_cases ht : letter g o ∈ a.pureWords J
  · have hn := (mem_filter.mp ht).2.2
    have hx : ¬ Supply.Period.freeOn a J (letter g o) := fun h => Brief.no_mix hn h.1
    rw [forIdle,ite_eq_left ht,vacant,ite_eq_right hx,add_zero,flatUnit]
    split
    next he =>
      have hi := Supply.Pins.same_width a (at_book.mp ho).1 (at_book.mp ho).2 hn he
      exact le_of_eq (congrArg (Nat.cast (R:=ℚ)) hi.symm)
    exact Nat.cast_nonneg _
  rw [forIdle,ite_eq_right ht,zero_add]
  exact vacant_cost a J o ho

variable [Fintype E] [QCode V] [QCode E] [QCode D] [Nonempty V] {Z : Finset (TrialID V E)}
    (M : Round a Z b key L s₀ τ z)
include M in
theorem idle_cover (N : Registers a) (J : Finset V) :
    (stage a z J).x * (∑ i ∈ a.pureWords J,flatPrice g P F h T i) +
    (∑ i ∈ g.labels P h,passive a z J i*g.publicTime P h i) ≤
      (stage a z J).x * limitPrice a J (N.names J) s₀ L τ z := by
  have hw := idle_right a J
  have ht := Supply.Period.idle M N J _ hw.1 hw.2
  rw [total.add,idle_total] at ht
  rw [←vacant_fee,←mul_add]
  exact mul_le_mul_of_nonneg_left ht (M.bounds J).x

end
end R65.Ledger
