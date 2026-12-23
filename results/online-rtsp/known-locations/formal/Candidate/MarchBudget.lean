import Candidate.StateSize
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}
variable {a0 : Station V} {stations rest : List (Station V)}
    {parts : V → List V} {home x y : V} {trace : List (Output V)}

def coverBalance (k M n : Nat) (b : Rat) := width b+n*(k*M)
def allowance (k M n : Nat) (time b H : Rat) :=
  let y := coverBalance k M n b
  M+y+max (width time) (width H)+n*(k*(M+y))

theorem slot_small (k M n : Nat) (time b H : Rat) :
    let x := allowance k M n time b H
    M≤x ∧ width time≤x ∧ width b≤x ∧ width H≤x := by
  simp only [allowance,coverBalance];omega

theorem slot_shift (money : width B≤width b+L*M) (n : Nat) :
    coverBalance L M n B≤coverBalance L M (n+1) b := by
  rw [coverBalance,coverBalance,Nat.succ_mul];omega

theorem slot_later (money : width B≤width b+L*M)
    (late : width T≤width time+L*(M+width b)) (credit : width K≤width H+L*(M+width b))
    (n : Nat) :
    allowance L M n T B K≤allowance L M (n+1) time b H := by
  have e := slot_shift money n
  have hi : width b≤coverBalance L M (n+1) b := Nat.le_add_right ..
  have v := Nat.mul_le_mul_left L (Nat.add_le_add_left hi M)
  have k := Nat.mul_le_mul_left n (Nat.mul_le_mul_left L (Nat.add_le_add_left e M))
  dsimp only [allowance];rw [Nat.succ_mul];omega

def under (D : Nat) (q : State V) :=
  width q.2.2.2.1≤D ∧ width q.2.1≤D ∧ width q.2.2.2.2.1≤D ∧ width q.2.2.2.2.2≤D

def historyBound (D : Nat) (p : Record V) :=
  under D p.1 ∧ ∀ j∈p.2, under D j.1

omit [DecidableEq V] in
theorem historyBound.more {q : Record V} (b : historyBound M q) (p : M≤N) :
    historyBound N q := by
  have aux (x : State V) (j : under M x) : under N x := by unfold under at *;omega
  exact ⟨aux _ b.1,fun k h => aux _ (b.2 k h)⟩

omit [DecidableEq V] in
theorem first_bound (n : Nat) (h : width R≤M) (time b H : Rat) (m : Bool) (x : V) :
    under (allowance L M n time b H) (x,time,m,R,b,H) :=
  let u := slot_small L M n time b H
  ⟨Nat.le_trans h u.1,u.2⟩

theorem frame_bound {k : Nat} (factor : StepFactor k) (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (a : Admissible pool parts (stations++rest)) (cap : ScaledList d pool (stations++rest) M)
    (z : Feasible (stations++rest) b H) (x : V) (time : Rat) (flat : Bool) :
    historyBound (allowance (k+5) M stations.length time b H)
      (frame g d pool π (x,time,flat,sizeOfList (stations++rest),b,H) stations) := by
  induction stations generalizing x time flat b H with
  | nil =>
    refine ⟨first_bound _ (cap.2.2.1 [] _ rfl) ..,?_⟩
    intro _ h;contradiction
  | cons y l ih =>
    rw [List.cons_append] at a cap z ⊢
    let q := (x,time,flat,sizeOfList (y::(l++rest)),b,H)
    let p := handle g d pool π y flat (time+d.d x y.1) (sizeOfList (y::(l++rest))) b H
    have w := (a.here z).work f strict π (time+d.d x y.1) flat
    have u : Increase (k+5) M time b H p := cap.step factor f strict (a.here z) π x time flat
    have t := ih a.tail cap.tail w.remaining y.1 p.1.1 p.2.1
    have e : jump g d pool π y q=(y.1,p.1.1,p.2.1,sizeOfList (l++rest),p.2.2.1,p.2.2.2.1) := by
      change (y.1,p.1.1,p.2.1,sizeOfList (y::(l++rest))-y.2.2.1,p.2.2.1,p.2.2.2.1)=_
      rw [remove_size]
    have j := t.more (slot_later u.budget u.clock u.credit l.length)
    rw [frame,e,List.length_cons]
    refine ⟨j.1,?_⟩
    intro leg h
    rcases List.mem_cons.mp h with rfl|r
    · exact first_bound _ (cap.2.2.1 [] _ rfl) ..
    · exact j.2 _ r

end OnlineRTSP.Listing

