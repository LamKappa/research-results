import RP.SF167.Coupled
namespace R67.Price
noncomputable section
open Finset
open scoped Classical

inductive SlotType
  | one | pass | away | many
  deriving DecidableEq

inductive Mode
  | lists | first | empty
  deriving DecidableEq

namespace Stats


def vector (u v w x : ℚ) : SlotType → ℚ
  | .one => u
  | .pass => v
  | .away => w
  | .many => x
def sum (b : Stats) (f : SlotType → ℚ) :=
  f .one*b.one + f .pass*b.across + f .away*b.away + f .many*b.many

def factor (x y : ℚ) := if 0<y then min 1 (x/y) else 0
def firstUnit (b : Stats) (x : ℚ) := factor (x*b.total) (b.one+2*b.across+2*b.away)
def flexUnit (b : Stats) (s : ℚ) := factor (s*b.total) (b.one+2*b.across+b.away)

def want (b : Stats) (k : Kind) (j : State) (s f : ℚ) : Mode → Prop
  | .lists => j=.A
  | .first => b.one < b.gross (support k j s f)
  | .empty => False
def rate (b : Stats) (k : Kind) (j : State) (s f : ℚ) : Mode → SlotType → ℚ
  | .lists =>
    if j = .A then
      if flexible k j then
        let t := b.flexUnit s
        vector t (2*t) t 0
      else vector (min s 1) s (min s 1) 0
    else vector (if j.hit then 0 else 1) 0 0 0
  | .first =>
    if b.want k j s f .first then
      let t := b.firstUnit (support k j s f)
      vector t (2*t) (2*t) 0
    else vector 1 0 0 0
  | .empty => vector 1 0 2 0

def value (b : Stats) (k : Kind) (j : State) (s f : ℚ) : Mode → ℚ
  | .lists => b.full k j s
  | .first => b.one+b.lift (support k j s f)
  | .empty => b.one+2*b.away

variable {b : Stats} {m : Mode} {k : Kind} {j : State} {x y s f : ℚ}

theorem factor_range (hx : 0 ≤ x) : 0 ≤ factor x y ∧ factor x y ≤ 1 := by
  unfold factor
  split
  next hy => exact ⟨le_min zero_le_one (div_nonneg hx hy.le), min_le_left ..⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem factor_exact (hx : 0 ≤ x) (hy : 0 ≤ y) : factor x y * y = min x y := by
  rw [factor]
  split
  next hh => rw [min_mul_of_nonneg _ _ hy,div_mul_cancel₀ _ hh.ne',one_mul,min_comm]
  next hn => rw [le_antisymm (le_of_not_gt hn) hy,zero_mul,min_eq_right hx]

theorem one_full (hb : b.valid) (hs : 0 ≤ s) :
    b.sum (b.rate k j s f .lists) = b.full k j s := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := id hb
  unfold rate full
  by_cases hj : j=.A
  · subst j
    by_cases hk : flexible k .A
    · have hh := factor_exact (mul_nonneg hs (nonnegative hb))
        (show 0 ≤ b.one+2*b.across+b.away by positivity)
      simp [hk,sum,vector,flexUnit,←hh]
      ring
    simp [hk,sum,vector];ring
  simp [hj,sum,vector]

theorem one_single (hb : b.valid) (x : ℚ) (hx : 0 ≤ x) :
    b.sum (vector (b.firstUnit x) (2*b.firstUnit x) (2*b.firstUnit x) 0)=b.gross x := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := id hb
  have hh := factor_exact (mul_nonneg hx (nonnegative hb))
    (show 0 ≤ b.one+2*b.across+2*b.away by positivity)
  simp [sum,gross,vector,firstUnit,←hh]
  ring

theorem positive_support (k : Kind) (j : State) (s f : ℚ) : 0 ≤ support k j s f := by
  unfold support
  split
  · exact le_max_left ..
  exact le_rfl

theorem sum_rate (hb : b.valid) (hs : 0 ≤ s) :
    b.sum (b.rate k j s f m) = b.value k j s f m := by
  cases m
  · exact one_full hb hs
  · rw [rate,value]
    split
    next h =>
      change b.one < b.gross _ at h
      rw [one_single hb _ (positive_support ..),lift,max_eq_right (sub_nonneg.mpr h.le)]
      ring
    next h =>
      change ¬b.one < b.gross _ at h
      rw [lift,max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
      simp [vector,sum]
  · simp [rate,value,vector,sum]
end Stats
end
end R67.Price
