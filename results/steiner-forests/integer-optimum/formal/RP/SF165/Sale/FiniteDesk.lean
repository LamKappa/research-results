/- C21 adaptation of RP/SF167/LocalServer.lean, SHA-256 857b53e0e8f0a69330da81244711b985fb7b39f91fe8aaa7265e4f427f39f2ae. -/
/- C21 adaptation of RP/SF167/FiniteDesk.lean, SHA-256 8a6b05bfe8b646a53da1958826f9d96a783bc3ec387b3273db735a35b1dc52bb. -/
import RP.SF165.Sale.PriceHistory
namespace R65.Sale
open Finset
open scoped Classical
noncomputable section
variable {T X : Type} [DecidableEq T] {d : Desk T} {b : Server T X} {s t : T → ℚ}


structure Visible (d : Desk T) (b : Server T X) : Prop where
  same : ∀ {s t : T → ℚ},(∀ i∈d.keys,s i=t i) → b.test s=b.test t
  level : ∀ {s t : T → ℚ},(∀ i∈d.keys,s i=t i) → ∀ i∈d.keys,b.level s i=b.level t i
  range : ∀ s i,i ∈ d.keys → 0 ≤ b.level s i ∧ b.level s i ≤ massCap
end
end R65.Sale
namespace R65.Sale
open Finset
open scoped Classical
noncomputable section
variable {T X : Type} [DecidableEq T] {d : Desk T} {b : Server T X} {s t : T → ℚ}


abbrev Panel (d : Desk T) := ↥d.keys → ℚ
abbrev Log (d : Desk T) (X : Type) := ℕ × Panel d × List (Trade T X)
def entries (d : Desk T) (s : T → ℚ) : Panel d := fun i => s i.val
def recover (d : Desk T) (v : Panel d) : T → ℚ :=
  fun i => if hi : i ∈ d.keys then v ⟨i,hi⟩ else 0
def identify (d : Desk T) (z : Track T X) : Log d X :=
  (z.seen,entries d z.current,z.bought)
def first (d : Desk T) (X : Type) : Log d X := (0,fun _ => 0,[])
def consult (d : Desk T) (b : Server T X) (v : Panel d) :=
  b.test (d.shown (recover d v))
def clip (r : ℚ) := max 0 (min massCap r)
def advance (d : Desk T) (b : Server T X) (z : Log d X) : Log d X :=
  (z.1+1,fun i => min ceiling (z.2.1 i+d.step*truncate (clip
    (b.level (d.shown (recover d z.2.1)) i.val))),z.2.2)
def purchase (d : Desk T) (z : Log d X) (q : Trade T X) : Log d X :=
  (z.1,fun i => if i.val∈q.names then z.2.1 i-d.step else z.2.1 i,q::z.2.2)
def change (d : Desk T) (b : Server T X) (z : Log d X) : Log d X :=
  if z.1<d.rounds then
    match consult d b z.2.1 with
    | some q => purchase d z q
    | none => advance d b z
  else z

theorem recovered (d : Desk T) (s : T → ℚ) :
    ∀ i∈d.keys,d.shown (recover d (entries d s)) i=d.shown s i := by
  intro i hi
  rw [Desk.shown,Desk.shown,recover,dite_eq_left hi];rfl

theorem advanced (hv : Visible d b) (z : Track T X) :
    advance d b (identify d z) =
      identify d (⟨z.seen+1,d.grow z.current (truncate ∘ b.level (d.shown z.current)),z.bought⟩ :
        Track T X) := by
  have he (i : ↥d.keys) : clip
      (b.level (d.shown (recover d (entries d z.current))) i.val) =
        b.level (d.shown z.current) i.val := by
    have hx := hv.range (d.shown z.current) _ i.property
    rw [clip,hv.level (recovered d z.current) _ i.property,min_eq_right hx.2,max_eq_right hx.1]
  simp only [advance,identify,he,entries]
  rfl

theorem observable (hv : Visible d b) (z : Track T X) :
    change d b (identify d z) =
      identify d (if z.seen < d.rounds then d.act b z else z) := by
  rw [change]
  by_cases hx : z.seen < d.rounds
  · rw [ite_eq_left (show (identify d z).1<d.rounds from hx),ite_eq_left hx]
    have he : consult d b (identify d z).2.1=b.test (d.shown z.current) :=
      hv.same (recovered d z.current)
    rw [he,Desk.act]
    cases b.test _
    · exact advanced hv z
    rfl
  rw [ite_eq_right (show ¬(identify d z).1<d.rounds from hx),ite_eq_right hx]

theorem simulated (hv : Visible d b) (n : ℕ) :
    (change d b)^[n] (first d X)=identify d (d.run b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,observable hv,Desk.run]

theorem orders (hv : Visible d b) :
    ((change d b)^[d.fuel] (first d X)).2.2=d.sales b := by rw [simulated hv];rfl

end
end R65.Sale
