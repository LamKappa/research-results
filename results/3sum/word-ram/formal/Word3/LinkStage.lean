import Word3.LinkVisits

/-! The observable tally after a level is the full mathematical W_j.
Neither the ordinal scan nor the physical directory uses a proof-only
enumeration of shifts. -/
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

variable {hb : 0 < b.batches}

def Live (C : Context X) (x : X) (D : Device) (B s j : ℕ) (m : Store) :=
  point B s D C x m ∧ m 0 = B ∧ m 15 = j

omit [Fact p.Prime] in
theorem Live.preserve (r : Runway P C x B s D z) (h : Live C x D B s j m)
    (e : Except16 B s m n) : Live C x D B s j n :=
  ⟨r.stable _ _ h.1 e.quiet,e.1.trans h.2.1,
    (e.2 15 (by decide) (by decide) (.inl (by have := r.low;omega))).trans h.2.2⟩

def levelTime (work c : ℕ) := 3+(565+32*c)*work

theorem for_counts (r : Runway P C x B s D z) (free : Independent C)
    (program : Counts (session C P) (choice hb P) body z)
    (hj : j ≤ (P x).len)
    (space : ∀ i < (P x).extent j, (((P x).atOrdinal hb hj i).leftTab (C.fence x)).stop ≤ s)
    (hn : (P x).extent j ≤ D.limit)
    (budget : (P x).amount hj ≤ D.limit)
    (live : Live C x D B s j m) (ok : Safe D B m)
    (h16 : m 16 = (P x).extent j) (h19 : m 19=1) (zero : m (B+19)=0) :
    Achieves D (descend (callTrial (C.fence x) body)) m
      (levelTime ((P x).duration hj false) (fee (C.n x) z)) fun n =>
        Except16 B s m n ∧ Safe D B n ∧ n (B+19) = (P x).amount hj ∧ n 16=0 := by
  let f := fun i => (P x).atOrdinal hb hj i
  let Q := fun v : ℕ => fun y : Store => y (B+19) = v
  let cost := fun i => (f i).work false
  let cnt := fun i => (f i).count
  have count : sumN ((P x).extent j) cnt = (P x).amount hj :=
    (P x).amount_eq hb hj
  have work : sumN ((P x).extent j) cost = (P x).duration hj false :=
    (P x).duration_eq hb hj false
  have h := visits (body:=callTrial (C.fence x) body) (N:=(P x).extent j)
    (c:=fee (C.n x) z) r.low r.area Q id 1 cost cnt cnt
    (fun _ _ _ h e => (e _ (by omega)).trans h) (fun _ _ v => by simp)
    (Live C x D B s j) (fun _ _ h => Live.preserve r h)
    (fun i hi u m state q h16 fit h => visit_trial r free program state.1 state.2.1 fit
      hj hi state.2.2 h16 q (space i hi) (by simpa using h))
    0 ok live zero (by simpa [count]) h16 h19 hn
  rw [count,zero_add,work] at h
  refine h.le ?_
  have h' := (P x).duration_min hj false
  unfold stepsTime levelTime
  rw [Nat.add_mul,Nat.mul_assoc 32,mul_comm (fee (C.n x) z)]
  omega

end Host
end Word3.Probe.Link
