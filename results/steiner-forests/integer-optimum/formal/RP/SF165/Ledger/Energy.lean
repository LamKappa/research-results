import RP.SF165.Ledger.BasicDays

/-! Reindex physical opportunities by original edge. Each query sees
one set of original orders and one and the same weight for a given
edge throughout the comparison, including missed special occurrences. -/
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

open Supply.Pins.Measurement (uses core)
variable {X : Type} [AddCommGroup X] [Module Bit X]
    {B : Finset (Mask D)} {A : Finset E} {v : E → ℚ} {M₀ : Mask D →ₗ[Bit] X}


def offered (a : Season.Scene g P F h Y T) (J : Finset V) (o : Occ V E) :=
  letter g o ∈ a.pureWords J ∨ special a J o

def savedAt (g : Net V E D) (P F : Finset E) (J : Finset V)
    (v : E → ℚ) (o : Occ V E) := ∑ e ∈ crossings g (tree g P F J) o,v e

def occurs (a : Season.Scene g P F h Y T) (J : Finset V) (e : E) (o : Occ V E) :=
  if offered a J o ∧ e ∈ crossings g (tree g P F J) o then (1:ℚ) else 0

def mass (a : Season.Scene g P F h Y T) (J : Finset V) (e : E) :=
  total (book g T) (occurs a J e)

omit [DecidableEq D] in
theorem mass_nn (a : Season.Scene g P F h Y T) (J : Finset V) (e : E) :
    0 ≤ mass a J e :=
  total.nn fun _ _ => by unfold occurs;split <;> norm_num

omit [DecidableEq D] in
theorem measure_sum (a : Season.Scene g P F h Y T) (J : Finset V) (v : E → ℚ) :
    ∑ e ∈ F,mass a J e*v e =
      total (book g T) (fun o => if offered a J o then savedAt g P F J v o else 0) := by
  simp only [mass,total,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  by_cases he : offered a J o
  · rw [ite_eq_left he,savedAt,sum_mul]
    have hc : crossings g (tree g P F J) o ⊆ F := fun e h =>
      tree_sub (mem_filter.mp h).1
    symm
    conv_lhs => rw [←inter_eq_right.mpr hc,←filter_mem_eq_inter,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hv : e ∈ crossings g (tree g P F J) o <;> simp [occurs,he,hv,mul_comm]
  simp only [occurs,he,false_and,ite_false,zero_mul,sum_const_zero]

omit [DecidableEq D] in
theorem offered_timely (hx : offered a J o) :
    J ∈ owners g P F (letter g o) ∧ timely g P F T a.cap J (letter g o) := by
  rcases hx with hi|hs
  · exact timely_pure hi
  exact ⟨hs.2.1,hs.2.2.1 _ hs.2.1⟩

def unused (a : Season.Scene g P F h Y T) (J : Finset V) (M₀ : Mask D →ₗ[Bit] X)
    (o : Occ V E) : ℚ :=
  if offered a J o then Era.weight g (tree g P F J \ core F a.paths M₀) o else 0

omit [DecidableEq D] in
theorem price_idle (a : Season.Scene g P F h Y T) (J : Finset V) (M₀ : Mask D →ₗ[Bit] X) :
    timelyOnly a J (unused a J M₀) ∧ Held g (tree g P F J \ core F a.paths M₀) T (unused a J M₀) := by
  constructor
  · intro o _ ho
    by_cases hx : offered a J o
    · exact offered_timely hx
    rw [unused,ite_eq_right hx] at ho
    exact (lt_irrefl _ ho).elim
  intro o _
  unfold unused
  split
  · exact le_rfl
  exact Nat.cast_nonneg _

omit [DecidableEq D] in
theorem remaining_price (a : Season.Scene g P F h Y T) (J : Finset V)
    (M₀ : Mask D →ₗ[Bit] X) :
    (∑ e ∈ F,if M₀ (a.paths e) = 0 then mass a J e else 0) =
      total (book g T) (unused a J M₀) := by
  let v := fun e => if M₀ (a.paths e)=0 then (1:ℚ) else 0
  trans ∑ e ∈ F,mass a J e*v e
  · simp only [v,mul_ite,mul_one,mul_zero]
  rw [measure_sum]
  apply total.eq
  intro o _
  unfold unused
  split
  · have he : crossings g (tree g P F J \ core F a.paths M₀) o =
        (crossings g (tree g P F J) o).filter (fun e => M₀ (a.paths e)=0) := by
      ext e
      by_cases hb : e ∈ tree g P F J
      · simp [crossings,Net.crossingSet,core,hb,tree_sub hb,and_comm]
      simp [crossings,Net.crossingSet,hb]
    rw [savedAt,show (∑ e ∈ crossings g (tree g P F J) o,v e) =
        ∑ e ∈ crossings g (tree g P F J) o with M₀ (a.paths e)=0,(1:ℚ) from
        (sum_filter ..).symm,sum_const,nsmul_eq_mul,mul_one,←he]
    rfl
  exact rfl

end
end R65.Ledger
