import Param.Statement

/-! A dispatch policy specified by dated shipments, independently of the
permanent-record step relation. As in the original model, inputs are
newest first. Shipment lists are in order of first use, **oldest first**.
A list position is a permanent physical bin identity, even after departure.
The policy is defined only on histories satisfying the size promise. -/
noncomputable section
namespace OBP.Dispatch

structure Trip where
  goods : Bin
  time : ℝ

abbrev Schedule := List Trip
def loads (s : Schedule) : List Bin := s.map Trip.goods
def cargo (s : Schedule) : Bin := (loads s).sum

def Safe (b : Trip) : Prop :=
  vol b.goods ≤ 1 ∧ ∀ x ∈ b.goods, x.a ≤ b.time ∧ b.time ≤ x.d

def Complete (xs : List Item) (s : Schedule) : Prop :=
  cargo s = (xs : Bin) ∧ ∀ b ∈ s, b.goods ≠ 0 ∧ Safe b

/-- Offline, slots and dates can be fixed in advance. Each arrival
puts just this occurrence into one slot. Dates never change, and the
non-strict time test allows arrivals on the dispatch date itself. -/
inductive Loaded : List Item → Schedule → Prop
  | empty (s : Schedule) (h : ∀ b ∈ s, b.goods = 0) : Loaded [] s
  | put {xs : List Item} {p q : Schedule} {b : Bin} {t : ℝ} {x : Item}
      (h : Loaded xs (p ++ ⟨b,t⟩ :: q)) (room : vol b + x.s ≤ 1)
      (arrived : x.a ≤ t) (due : t ≤ x.d) :
      Loaded (x :: xs) (p ++ ⟨x ::ₘ b,t⟩ :: q)

def Achievable (xs : List Item) (n : ℕ) : Prop :=
  ∃ s : Schedule, s.length = n ∧ Loaded xs s ∧ ∀ b ∈ s, b.goods ≠ 0

open Classical in
def optimum (xs : List Item) : ℕ :=
  if h : ∃ n, Achievable xs n then Nat.find h else 0

/-- When the next arrival is at t, past departures cannot be changed or
backdated. Cargo is irrevocable. New rows can only be appended. This law
does not say which row grows or how many rows change. -/
inductive Persists (t : ℝ) : Schedule → Schedule → Prop
  | more (q : Schedule) (h : ∀ b ∈ q, t ≤ b.time) : Persists t [] q
  | keep {b c : Trip} {p q : Schedule}
      (retain : b.goods ≤ c.goods)
      (fixed : b.time < t ∨ c.time < t → b = c)
      (rest : Persists t p q) : Persists t (b :: p) (c :: q)

variable {η : ℝ}

theorem prior {x : Item} {xs} (h : Param.Input η (x :: xs)) : Param.Input η xs :=
  ⟨h.1.1, fun y hy => h.2 y (List.mem_cons_of_mem x hy)⟩

/-- The response to a prefix includes the dispatches that would occur if
there were no further arrivals. Only dispatches strictly before the next
arrival are committed. The next arrival can be at the same real time.
Neither an end signal nor a future arrival time is an argument. -/
structure Rule (η : ℝ) where
  plan : ∀ xs, Param.Input η xs → Schedule
  valid : ∀ xs h, Complete xs (plan xs h)
  causal : ∀ x xs (h : Param.Input η (x :: xs)),
    Persists x.a (plan xs (prior h)) (plan (x :: xs) h)

def Rule.count (A : Rule η) (xs : List Item) (h : Param.Input η xs) : ℕ :=
  (A.plan xs h).length

def Rule.bound (A : Rule η) (p C : ℝ) : Prop :=
  ∀ xs (h : Param.Input η xs), (A.count xs h : ℝ) ≤ p * optimum xs + C

/-- An item can enter a physical bin exactly when that bin has not
left before this arrival and still has room. -/
def Eligible (x : Item) (b : Trip) := x.a ≤ b.time ∧ vol b.goods + x.s ≤ 1

def Due (s : Schedule) : Prop :=
  ∀ b ∈ s, ∃ y ∈ b.goods, b.time = y.d

open Classical in
/-- Scan from oldest to newest, skipping departed or overfull choices. -/
def scan (x : Item) : Schedule → List Bin
  | [] => [{x}]
  | b :: bs => if Eligible x b then (x ::ₘ b.goods) :: loads bs
    else b.goods :: scan x bs

def Rule.First (A : Rule η) : Prop :=
  (∀ xs h, Due (A.plan xs h)) ∧
    ∀ x xs (h : Param.Input η (x :: xs)),
      loads (A.plan (x :: xs) h) = scan x (A.plan xs (prior h))

/-- Full content of the optimum statements, with the offline schedule
minimum and the cost of the dated policy. -/
structure Exact (η R : ℝ) : Prop where
  lower : ∀ (A : Rule η) (p C : ℝ) (m : ℕ), p < R →
    ∃ (xs : List Item) (h : Param.Input η xs), m ≤ optimum xs ∧ p * optimum xs + C < A.count xs h
  existsFirst : ∃ A : Rule η, A.First
  upper : ∀ A : Rule η, A.First → ∀ xs (h : Param.Input η xs),
    (A.count xs h : ℝ) ≤ optimum xs + (R-1)*vol (xs : Bin) ∧
    (optimum xs : ℝ) + (R-1)*vol (xs : Bin) ≤ R * optimum xs
  absolute : ∀ p, (∃ A : Rule η, A.bound p 0) ↔ R ≤ p
  asymptotic : ∀ p, (∃ (A : Rule η) (C : ℝ), A.bound p C) ↔ R ≤ p
  first : ∀ A : Rule η, A.First → ∀ p,
    (A.bound p 0 ↔ R ≤ p) ∧ ((∃ C, A.bound p C) ↔ R ≤ p)

end OBP.Dispatch

namespace OBP.Dispatch

/-- Target for Theorems 1 and 7. Membership in the promised domain is
the only input assumption. No schedule-to-record correspondence is assumed. -/
def Targets : Prop :=
  Exact 1 (16/7) ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 → Exact η (Param.ratio (max 2 ⌊1/η⌋₊))

end OBP.Dispatch
