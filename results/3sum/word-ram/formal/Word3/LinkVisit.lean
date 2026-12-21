import Word3.LinkBridge

/-! Single pass on the caller's real memory. Word B+19 is the raw
level count and B+24 is the private directory base. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}
namespace Host
open Ram.Relocate

variable {P : X → Panel α b} {x : X} {B s z i j : ℕ}
    {D : Device} {m n : Store} {body : Ram.Code}

def visitorCost (cost : ℕ) := 32*(16+cost+1)

variable {hb : 0 < b.batches}

theorem visit_trial (r : Runway P C x B s D z)
    (free : Independent C)
    (program : Counts (session C P) (choice hb P) body z)
    (pos : point B s D C x m) (base : m 0=B) (ok : Safe D B m)
    (hj : j ≤ (P x).len) (hi : i < (P x).extent j) (h15 : m 15=j) (h16 : m 16=i)
    {u : ℕ} (total : m (B+19) = u)
    (space : (((P x).atOrdinal hb hj i).leftTab (C.fence x)).stop ≤ s)
    (budget : u + ((P x).atOrdinal hb hj i).count ≤ D.limit) :
    Achieves D (callTrial (C.fence x) body) m
      (visitorCost (((P x).atOrdinal hb hj i).work false * fee (C.n x) z)) fun n =>
        outer B s m n ∧ Safe D B n ∧ n (B+19) = ((u+((P x).atOrdinal hb hj i).count:ℕ):ℤ) := by
  let y : Visit P := ⟨x,⟨j,Nat.lt_succ_of_le hj⟩,⟨i,hi⟩⟩
  let d := localDev D B s m
  have cap : Enough (session C P) z y d := (r.enough m).pull (session_down C P)
  let v := Ram.set (view B m) 24 (C.fence x)
  have a : Run d.input d.length d.words d.limit (.atom (.const 24 (C.fence x)))
      (view B m) v 16 :=
    .atom (by have := r.fence;have := r.top;change 24 < s;omega)
      (by simp only [Instr.value,Int.natAbs_natCast];exact r.top.trans cap.short)
  have pv : C.ready x d v := free pos
  have live : (session C P).ready y d v :=
    ⟨pv,by have := r.low;change 8 ≤ B-9;omega,h15,h16⟩
  have v19 : v 19 = u := (set_ne _ _ (by decide : 19 ≠ 24)).trans total
  have h := program y d v cap live (a.safe ok) (C.fence x) le_rfl space (set_same ..) u v19 budget
  obtain ⟨n,t,hb0,c,hv,_,_⟩ := h
  have run : Achieves d (.seq (.atom (.const 24 (C.fence x))) body)
      (view B m) (16+((P x).atOrdinal hb hj i).work false * fee (C.n x) z+1)
      (fun n => n 19 = ((u+((P x).atOrdinal hb hj i).count:ℕ):ℤ)) :=
    ⟨_,_,a.seq hb0,Nat.add_le_add_right (Nat.add_le_add_left c _) _,hv⟩
  exact simulate r.area base ok run

end Host
end Word3.Probe.Link
