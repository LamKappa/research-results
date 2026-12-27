import Candidate.Offline2087.Residual
import Candidate.Reduction

/-! §3.2: deterministically collect the joint quota, including several
tickets at one vertex and several visits of that vertex. This file concerns
how the three real walks are used, not yet their construction. -/
namespace Offline2087.Window
open OnlineRTSP Price
open Tail (q p)
variable {V : Type} [DecidableEq V]

structure Ticket (V : Type) where
  site : V
  openAt : Nat
  value : Rat
  direct : Bool

def hitRate (X : Vector3) : Nat → Rat
  | 0 => q*X 0
  | 1 => q*X 1
  | 2 => q*X 2+p*X 0
  | _ => 0

def future (X : Vector3) (k j : Nat) := residual (max k j) X
def asked (t : Ticket V) (j : Nat) (h : Ticket V → Bool) :=
  !(h t) && decide (t.openAt ≤ j)
def after (j : Nat) (h : Ticket V → Bool) (route : List V) (t : Ticket V) :=
  h t || (decide (t.openAt ≤ j) && decide (t.site ∈ route))
def credit (Y : V → Vector3) (j : Nat) (h : Ticket V → Bool) (t : Ticket V) :=
  if asked t j h then t.value*future (Y t.site) t.openAt (j+1) else 0
def owe (Y : V → Vector3) (j : Nat) (h : Ticket V → Bool) (t : Ticket V) :=
  if h t then 0 else t.value*future (Y t.site) t.openAt j
def proposed (Y : V → Vector3) (j : Nat) (h : Ticket V → Bool) (t : Ticket V) :=
  hitRate (Y t.site) j * credit Y j h t
def paid (Y : V → Vector3) (j : Nat) (h : Ticket V → Bool) (route : List V) (t : Ticket V) :=
  if t.site ∈ route then credit Y j h t else 0

theorem future_step (X : Vector3) (k j : Nat) (hj : j<3) (e : k ≤ j) :
    future X k j = (1-hitRate X j)*future X k (j+1) := by
  rw [future,future,Nat.max_eq_right e,Nat.max_eq_right (show k ≤ j+1 by omega)]
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases h with rfl|rfl|rfl <;> simp [residual,takeFactor,hitRate] <;> grind

theorem future_final (X : Vector3) (k : Nat) : future X k 3 = 1 := by
  have a : ¬max k 3 ≤ 0 := by omega
  have b : ¬max k 3 ≤ 1 := by omega
  have c : ¬max k 3 ≤ 2 := by omega
  simp only [future,residual,takeFactor,ite_eq_right a,ite_eq_right b,ite_eq_right c]
  grind

theorem real_update (Y : V → Vector3) (j : Nat) (hj : j < 3)
    (h : Ticket V → Bool) (route : List V) (t : Ticket V) :
    owe Y (j+1) (after j h route) t + paid Y j h route t =
      owe Y j h t + proposed Y j h t := by
  unfold owe paid proposed credit asked after
  by_cases a : t.openAt ≤ j
  · rw [future_step _ _ _ hj a]
    cases h t <;> by_cases c : t.site ∈ route <;> simp [a,c] <;> grind
  · have u : future (Y t.site) t.openAt j = future (Y t.site) t.openAt (j+1) := by
      rw [future,future,Nat.max_eq_left (by omega),Nat.max_eq_left (by omega)]
    rw [u]
    cases h t <;> simp [a] <;> grind

def meets (Y : V → Vector3) (l : List (Ticket V)) (j : Nat)
    (h : Ticket V → Bool) (w : List V) :=
  sumOn l (proposed Y j h) ≤ sumOn l (paid Y j h w)

theorem progress {Y : V → Vector3} {l : List (Ticket V)} {j : Nat} (hj : j<3)
    {h : Ticket V → Bool} {w : List V} (met : meets Y l j h w) :
    sumOn l (owe Y (j+1) (after j h w)) ≤ sumOn l (owe Y j h) := by
  have eq := sumOn_congr l (fun t _ => real_update Y j hj h w t)
  rw [sumOn_add,sumOn_add] at eq
  unfold meets at met;grind

def remains (h : Ticket V → Bool) (t : Ticket V) := if h t then (0:Rat) else t.value
def expected (Y : V → Vector3) (t : Ticket V) :=
  if t.direct then (0:Rat) else t.value * residual t.openAt (Y t.site)

theorem three {Y : V → Vector3} {l : List (Ticket V)} {w₀ w₁ w₂ : List V}
    (m₀ : meets Y l 0 Ticket.direct w₀)
    (m₁ : meets Y l 1 (after 0 Ticket.direct w₀) w₁)
    (m₂ : meets Y l 2 (after 1 (after 0 Ticket.direct w₀) w₁) w₂) :
    sumOn l (remains (after 2 (after 1 (after 0 Ticket.direct w₀) w₁) w₂)) ≤
      sumOn l (expected Y) := by
  have a := Rat.le_trans (progress (by decide) m₂)
    (Rat.le_trans (progress (by decide) m₁) (progress (by decide) m₀))
  have u (h : Ticket V → Bool) : owe Y 3 h = remains h := by
    funext t;rw [owe,future_final,Rat.mul_one,remains]
  have v : owe Y 0 Ticket.direct = expected Y := by
    funext t;rw [owe,future,Nat.max_zero,expected]
  rwa [u,v] at a

theorem genuine (w₀ w₁ w₂ : List V) (t : Ticket V) :
    after 2 (after 1 (after 0 Ticket.direct w₀) w₁) w₂ t = true ↔
      t.direct ∨ t.openAt ≤ 0 ∧ t.site ∈ w₀ ∨ t.openAt ≤ 1 ∧ t.site ∈ w₁ ∨
      t.openAt ≤ 2 ∧ t.site ∈ w₂ := by
  simp only [after,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  grind

end Offline2087.Window
