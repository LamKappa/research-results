import DD.Block.Rung
namespace DD.Block
open KSum Finset Twig Early Budget Price
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι} {X Y : Branch V}
    {R d u : ℝ} {S : Finset V}

namespace Branch
def cross (X Y : Branch V) (S : Finset V) :=
  if Y.v ∉ S then min X.x (Y.carry S) else X.x
def point (X : Branch V) (S : Finset V) := if X.v ∈ S then X.x else 0

theorem solid_range (u : A.Region X.t) (x : 0 ≤ X.w) (S : Finset V) :
    0 ≤ X.carry S ∧ X.carry S ≤ X.r := carry_range S u.sorted u.legal x
end Branch

namespace Rung
open Branch
variable (h : Rung A X Y)
include h

theorem eqF (S : Finset V) :
    X.charge S = X.point S + Y.charge S + spend (X.v ∉ S) X.w (X.cross Y S) :=
  (h.signal_eq S).2
theorem eqY (S : Finset V) : X.carry S = remain (X.cross Y S) X.w :=
  (h.signal_eq S).1

omit h in
theorem can_open (R : ℝ) (S : Finset V) :
    ((Twig.table R S (.tip X.v)).edge X.x).o ≤ X.point S := by
  by_cases e : X.v ∈ S
  · simp [Twig.table,e,Port.edge,point]
  · simp [Twig.table,e,Port.edge,point]

theorem saved (b : Y.Soft R S d) : X.Solid R S d := by
  let z := X.cross Y S
  let tip := (Twig.table R S (.tip X.v)).edge X.x
  let p := tip.join (Y.port R S)
  let f := X.point S + Y.charge S - d
  have l : p.o ≤ f := by
    have gt := add_le_add (can_open (X:=X) R S) b.1
    change _ ≤ X.point S + (Y.charge S-d) at gt
    rw [←add_sub_assoc] at gt;exact gt
  have service (e : X.v ∉ S) : p.s ≤ f+X.x := by
    have a : tip.s = X.x := by simp [tip,Twig.table,Port.edge,e]
    have j : X.point S = 0 := ite_eq_right e
    refine (min_le_left ..).trans ?_
    rw [a];unfold f;rw [j];linarith only [b.1]
  have done (e : X.v ∉ S) : p.c ≤ f+z := by
    by_cases k : Y.v ∉ S
    · have a : tip.c = 0 := by simp [tip,Twig.table,Port.edge,e]
      have j : X.point S = 0 := ite_eq_right e
      have b1 : p.c ≤ f+Y.carry S := by
        refine (min_le_left ..).trans ?_
        rw [a];unfold f;rw [j];linarith only [b.2 k]
      have b2 : p.c ≤ f+X.x := (min_le_right ..).trans (service e)
      rw [show z = min X.x (Y.carry S) from ite_eq_left k,←min_add_add_left]
      exact le_min b2 b1
    · rw [show z = X.x from ite_eq_right k]
      exact (min_le_right ..).trans (service e)
  have z0 : 0 ≤ z := by
    unfold z Branch.cross;split
    · exact le_min h.x0 (solid_range h.below h.child S).1
    · exact h.x0
  have paid : X.charge S-d = f+spend (X.v ∉ S) X.w z := by
    rw [h.eqF]
    dsimp only [f,z];ring
  have v : X.port R S = p.edge X.w := h.port_eq ..
  refine ⟨?_,?_,?_,?_,solid_range h.good h.w0 S⟩
  · rw [v,paid]
    change min p.c (p.o+X.w) ≤ _
    by_cases m : X.v ∉ S
    · rw [spend,ite_eq_left m,min_comm X.w,←min_add_add_left]
      exact min_le_min (done m) (add_le_add l le_rfl)
    · rw [spend,ite_eq_right m]
      exact (min_le_right ..).trans (add_le_add l le_rfl)
  · intro m
    rw [v,paid,h.eqY,spend,ite_eq_left m]
    have e : min X.w z + remain z X.w = z := by
      unfold remain;rcases le_total X.w z with q|q
      · rw [min_eq_left q,max_eq_right (sub_nonneg.mpr q)];ring
      · rw [min_eq_right q,max_eq_left (sub_nonpos.mpr q),add_zero]
    rw [add_assoc,show remain (X.cross Y S) X.w = remain z X.w from rfl,e]
    exact done m
  · intro m
    rw [v,paid,spend,ite_eq_left m,Branch.length]
    change p.s+X.w ≤ _
    linarith only [service m,le_min h.w0 z0]
  · intro m n
    have c : X.w ≤ z := by
      rw [h.eqY,remain] at n
      exact (sub_pos.mp ((lt_max_iff.mp n).resolve_left (lt_irrefl _))).le
    rw [v,paid,spend,ite_eq_left m,min_eq_left c]
    change p.s+X.w ≤ _
    linarith only [service m]

theorem next_gain {f : Finset V → ℝ} (g : Y.Gain R f) : X.Gain R f :=
  fun S => h.saved (g S).soft
end Rung
end
end DD.Block
