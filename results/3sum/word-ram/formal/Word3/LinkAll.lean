import Word3.LinkController

/-! Count every level, including zero. The resulting value is the
integer quantity used by the second selection gate. -/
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

variable {hb : 0 < b.batches} {u : ℕ}

def initialSum {r : ℕ} (f : Fin r → ℕ) (i : ℕ) :=
  ∑ j, if j.val < i then f j else 0

theorem initial_step {r : ℕ} (f : Fin r → ℕ) {i : ℕ} (hi : i < r) :
    initialSum f (i+1) = f ⟨i,hi⟩ + initialSum f i := by
  have he : f ⟨i,hi⟩ = ∑ j : Fin r, if j=⟨i,hi⟩ then f j else 0 := by simp
  unfold initialSum
  conv_rhs => lhs;rw [he]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j=⟨i,hi⟩
  · simp [h]
  · have hj : j.val ≠ i := fun eq => h (Fin.ext eq)
    simp [h,show (j.val < i+1) ↔ (j.val < i) by omega]

theorem initial_full {r : ℕ} (f : Fin r → ℕ) :
    initialSum f r = ∑ i, f i :=
  sum_congr rfl fun i _ => ite_eq_left i.isLt

def countLine (P : Panel α b) (j : Fin (P.len+1)) :=
  P.amount (Nat.le_of_lt_succ j.isLt)*2^(P.len-j.val)
def timeLine (P : Panel α b) (j : Fin (P.len+1)) :=
  P.duration (Nat.le_of_lt_succ j.isLt) false
def clock (m total c : ℕ) := 3+889*m+(565+32*c)*total
def allLevels (K : ℕ) (body : Ram.Code) := Ram.Code.loop 15 (controller K body)

def Placed (P : Panel α b) (hb : 0 < b.batches) (K s : ℕ) :=
  ∀ j, ∀ hj : j ≤ P.len, ∀ i < P.extent j,
    ((P.atOrdinal hb hj i).leftTab K).stop ≤ s

theorem score_loop (r : Runway P C x B s D z) (cap : Cap (P x) D.limit)
    (free : Independent C)
    (program : Counts (session C P) (choice hb P) body z)
    (space : Placed (P x) hb (C.fence x) s)
    (hj : j ≤ (P x).len+1)
    (budget : u + initialSum (countLine (P x)) j ≤ D.limit)
    (a : Regs (P x) B j u m) (ok : Safe D B m) (pos : point B s D C x m) :
    Achieves D (allLevels (C.fence x) body) m
      (clock j (initialSum (timeLine (P x)) j) (fee (C.n x) z)) fun n =>
        n 17 = ((u + initialSum (countLine (P x)) j:ℕ):ℤ) ∧ Safe D B n ∧ quiet B s m n := by
  have lo := r.low
  have hs := r.area.space
  induction j generalizing m u with
  | zero =>
    have done : m 15=0 := a.level
    exact ⟨_,_,.stop (by omega) done,by simp [clock,initialSum],
      by simpa [initialSum] using a.total,ok,quiet.refl _ _ _⟩
  | succ i ih =>
    have hi : i ≤ (P x).len := by omega
    rw [initial_step _ hj,←Nat.add_assoc] at budget
    have step : u+(P x).amount hi * 2^((P x).len-i) ≤ D.limit :=
      (Nat.le_add_right ..).trans budget
    obtain ⟨y,t₁,r₁,c₁,q,fy,ky⟩ := stage_run r cap free program hi (space i hi) step a ok pos
    obtain ⟨n,t₂,r₂,c₂,hn,fn',kn⟩ := ih (by omega) budget q fy (r.stable _ _ pos ky)
    rw [initial_step _ hj,initial_step _ hj,←Nat.add_assoc]
    have h15 := a.level
    refine ⟨_,_,.next (by omega) (by omega) r₁ r₂,?_,hn,fn',ky.trans kn⟩
    unfold stageTime at c₁
    unfold clock at c₂ ⊢
    simp only [timeLine,Nat.mul_add]
    omega

theorem all_levels (r : Runway P C x B s D z) (cap : Cap (P x) D.limit)
    (free : Independent C)
    (program : Counts (session C P) (choice hb P) body z)
    (space : Placed (P x) hb (C.fence x) s)
    (a : Regs (P x) B ((P x).len+1) 0 m) (ok : Safe D B m) (pos : point B s D C x m) :
    Achieves D (allLevels (C.fence x) body) m
      (clock ((P x).len+1) (P x).tally (fee (C.n x) z)) fun n =>
        n 17 = (P x).value ∧ Safe D B n ∧ quiet B s m n := by
  have h := score_loop r cap free program space le_rfl
    (u:=0) (by rw [initial_full,zero_add];exact cap.total) a ok pos
  rw [initial_full,initial_full,zero_add] at h
  exact h

end Host
end Word3.Probe.Link
