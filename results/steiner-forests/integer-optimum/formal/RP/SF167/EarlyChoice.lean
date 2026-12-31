import RP.SF167.Certificate
namespace R67.Price
noncomputable section
open Finset
open scoped Classical

/-- Raw durations at a single early pure signature. -/
structure Stats where
  one : ℚ
  across : ℚ
  away : ℚ
  many : ℚ

namespace Stats
def total (b : Stats) := b.one+b.across+b.away+b.many
def valid (b : Stats) :=
  0 ≤ b.one ∧ 0 ≤ b.across ∧ 0 ≤ b.away ∧ 0 ≤ b.many

def full (b : Stats) (k : Kind) (j : State) (s : ℚ) :=
  if j == .A then
    if flexible k j then min (s*b.total) (b.one+2*b.across+b.away)
    else min s 1*(b.one+b.away)+s*b.across
  else if j.hit then 0 else b.one

def gross (b : Stats) (x : ℚ) := min (x*b.total) (b.one+2*b.across+2*b.away)
def lift (b : Stats) (x : ℚ) := max 0 (b.gross x-b.one)
def active (b : Stats) (k : Kind) (j : State) (f : ℚ) :=
  if flexible k j then max 0 (b.across+b.away-b.one-f*b.total) else 0
def pitch (b : Stats) (k : Kind) (j : State) (t : Base) (s : ℚ) (qa : Bool) :=
  (Q-fee k j t s qa)*b.one + through k j s qa*b.across +
    detour k j s qa*b.away + third k j s qa*b.many
def transferAt (k : Kind) (j : State) (t : Base) (s f : ℚ) :=
  (if j.hit then t.D j else 0) - t.pay j f + alert k s

def supportCash (b : Stats) (k : Kind) (j : State) (s f : ℚ) :=
  let G := b.lift (support k j s f)
  (1-Q)*b.one+Q*b.full k j s+2*(omega₀-short)*b.away+β*G+
    short*min G (b.active k j f)

def ordinaryCost (b : Stats) (s v m : ℚ) :=
  (-1+r*v)*b.one+w*(b.across+b.away)+(w+C)*b.many+(m-s*v)*b.total

variable {b : Stats} {k : Kind} {j : State} {t : Base} {s f l z v x : ℚ}

theorem nonnegative (h : b.valid) : 0 ≤ b.total := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  unfold total
  positivity

theorem pitch_eq (b : Stats) (k : Kind) (j : State) (t : Base) (s : ℚ) :
    ∃ qa, b.pitch k j t s qa =
      Q*b.full k j s+(if j.hit then t.D j else 0)*b.one := by
  by_cases ha : j == .A
  · have he : j.hit=false := by rw [eq_of_beq ha];rfl
    by_cases hf : flexible k j
    · by_cases hh : s*b.total ≤ b.one+2*b.across+b.away
      · refine ⟨false,?_⟩
        simp [pitch,fee,through,detour,third,full,ha,he,hf,min_eq_left hh]
        unfold total
        ring
      refine ⟨true,?_⟩
      simp [pitch,fee,through,detour,third,full,ha,he,hf,min_eq_right (le_of_not_ge hh)]
      ring
    refine ⟨false,?_⟩
    simp [pitch,fee,through,detour,third,full,ha,he,hf]
    rcases le_total s 1 with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)];ring
    rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)];ring
  refine ⟨false,?_⟩
  cases hj : j.hit <;> simp [pitch,fee,through,detour,third,full,ha,hj]

def stretch (b : Stats) (x l : ℚ) (qb : Bool) :=
  -(if qb then 0 else (1-x)*l)*b.one +
    (if qb then 2*l else x*l)*(b.across+b.away) +
    (if qb then 0 else x*l)*b.many

theorem how_long (b : Stats) (x : ℚ) :
    ∃ qb, ∀ l, b.stretch x l qb = l*(b.gross x-b.one) := by
  rcases le_total (x*b.total) (b.one+2*b.across+2*b.away) with h|h
  · refine ⟨false,fun l => ?_⟩
    simp [stretch,gross,min_eq_left h]
    unfold total
    ring
  refine ⟨true,fun l => ?_⟩
  simp [stretch,gross,min_eq_right h]
  ring

end Stats
end
end R67.Price
