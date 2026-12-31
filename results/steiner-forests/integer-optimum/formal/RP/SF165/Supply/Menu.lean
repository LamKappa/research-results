import RP.SF165.Supply.Pouches

/-! The ordinary packet and the allowed alternatives share one ID.
The adjustment is a loss of prize; it is never a negative edge charge. -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open scoped Classical
variable {V E D I : Type} [DecidableEq E] {g : Net V E D}

structure Menu (D : Type) where
  main : Pouch D
  extra : List D
  reduction : ℚ
  nonnegative : 0 ≤ reduction

namespace Menu
variable (a : Menu D)

def packet : Option D → Pouch D
  | none => a.main
  | some d => fun _ => d

def fee : Option D → ℚ
  | none => 0
  | some _ => a.reduction

def choices (a : Menu D) : List (Option D) := none :: a.extra.map some

theorem normal : none ∈ a.choices := List.mem_cons_self
theorem single (d : D) : some d ∈ a.choices ↔ d ∈ a.extra := by simp [choices]

theorem fee_nonneg (m : Option D) : 0 ≤ a.fee m := by
  cases m with
  | none => exact le_rfl
  | some => exact a.nonnegative

def pick (p : Pouch D → Prop) : Option D :=
  if p a.main then none else a.extra.find? fun d => decide (p (fun _ => d))

theorem member (p : Pouch D → Prop) : a.pick p ∈ a.choices := by
  unfold pick
  split
  · exact a.normal
  cases he : a.extra.find? (fun d => decide (p (fun _ => d))) with
  | none => exact a.normal
  | some d => exact (a.single _).mpr (List.mem_of_find?_eq_some he)

theorem filled {p : Pouch D → Prop} {m : Option D} (hm : m ∈ a.choices)
    (hp : p (a.packet m)) : p (a.packet (a.pick p)) := by
  unfold pick
  split
  next h => exact h
  next h =>
    cases m with
    | none => exact (h hp).elim
    | some d =>
      have hd := (a.single d).mp hm
      cases he : a.extra.find? (fun d => decide (p (fun _ => d))) with
      | some j =>
        have hq := List.find?_some he
        exact of_decide_eq_true hq
      | none =>
        have hn := List.find?_eq_none.mp he d hd
        simp only [decide_eq_true_eq] at hn
        exact (hn hp).elim

theorem minimum {p : Pouch D → Prop} {m : Option D}
    (hp : p (a.packet m)) : a.fee (a.pick p) ≤ a.fee m := by
  cases m with
  | none => rw [pick,ite_eq_left (show p a.main from hp)]
  | some d =>
    cases a.pick p with
    | none => exact a.nonnegative
    | some => exact le_rfl

end Menu

def connects (g : Net V E D) (F : Finset E) (f : Pouch D) :=
  ∀ j : Width,g.walk F (g.ask (f j)).1 (g.ask (f j)).2

def covers (g : Net V E D) (X : Finset V) (f : Pouch D) :=
  ∀ j : Width,(g.ask (f j)).1 ∈ X ∧ (g.ask (f j)).2 ∈ X

def selected (g : Net V E D) (a : I → Menu D) (X : Finset V) (i : I) :=
  (a i).pick (covers g X)
def realized (g : Net V E D) (a : I → Menu D) (F : Finset E) (i : I) :=
  (a i).pick (connects g F)
def entry (g : Net V E D) (a : I → Menu D) (i : I) (m : Option D) :=
  (g.ask ((a i).packet m center)).1
def actual (a : I → Menu D) (u : I → ℚ) (m : I → Option D) (i : I) :=
  u i - (a i).fee (m i)
def earned (g : Net V E D) (a : I → Menu D) (u : I → ℚ) (F : Finset E) :=
  actual a u (realized g a F)

def Known (g : Net V E D) (a : I → Menu D) (F : Finset E) (i : I) :=
  connects g F ((a i).packet (realized g a F i))

def witnessed (g : Net V E D) (a : I → Menu D) (S : Finset I) (X : Finset V) :=
  ∀ i ∈ S,covers g X ((a i).packet (selected g a X i))

def adjustment (g : Net V E D) (a : I → Menu D) (S : Finset I) (X : Finset V) :=
  ∑ i ∈ S,(a i).fee (selected g a X i)

def Pinned (g : Net V E D) (H : Finset V) (F : Finset E) (x : V) :=
  ∃ v ∈ H, g.walk F x v

/-- The designated point and the prize of each actually claimed ID remain
fixed throughout this run. The final settlement can choose a cheaper
realization from the same purchased material. -/
structure Prefix (g : Net V E D) (a : I → Menu D) (H : Finset V) where
  material : Finset E
  claims : Finset I
  tag : I → Option D
  blank : ∀ i, i ∉ claims → tag i=none
  valid : ∀ i ∈ claims, tag i ∈ (a i).choices
  serve : ∀ i ∈ claims, connects g material ((a i).packet (tag i))
  hold : ∀ i ∈ claims, Pinned g H material (entry g a i (tag i))

variable {a : I → Menu D} {H : Finset V} {P Q R : Prefix g a H}

theorem Prefix.known (P : Prefix g a H) : ∀ i ∈ P.claims, Known g a P.material i :=
  fun i hi => (a i).filled (P.valid i hi) (P.serve i hi)

theorem Prefix.rate (P : Prefix g a H) (u : I → ℚ) :
    (∑ i ∈ P.claims, actual a u P.tag i) ≤ ∑ i ∈ P.claims, earned g a u P.material i :=
  sum_le_sum fun i hi => sub_le_sub_left ((a i).minimum (p:=connects g P.material) (P.serve i hi)) _

end
end R65.Supply.Sale
