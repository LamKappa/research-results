import Word3.LinkCapacity

/-! One program for the complete weighted trial on the caller's
original memory. The static prefix is chosen once for the whole family,
including the clocks and words used by the first and last headers. -/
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

theorem Counts.grow {Y : Type} {E : Context Y} {g : Y → Sample α b} {u : ℕ}
    (q : Counts E g body u) (h : u ≤ z) : Counts E g body z := by
  intro y d m e live fit base lo hi at24 total at19 cost
  exact (q y d m (e.into h) live fit base lo hi at24 total at19 cost).le
    (Nat.mul_le_mul_left _ (fee_mono _ h))

def score (K : ℕ) (config kernel : Ram.Code) :=
  Ram.Code.seq (start config) (allLevels K kernel)

def totalTime (len count c : ℕ) := 32*c+510+clock (len+1) count c+1

def timeFactor (len c : ℕ) := 32*c+514+889*(len+1)+(565+32*c)

theorem total_le (len count c : ℕ) :
    totalTime len count c ≤ (count+1)*timeFactor len c := by
  unfold totalTime clock timeFactor
  rw [Nat.add_mul count 1,one_mul]
  have h := Nat.mul_le_mul_left count
    (Nat.le_add_left (565+32*c) (32*c+514+889*(len+1)))
  rw [Nat.mul_comm count (565+32*c)] at h
  omega

omit [Fact p.Prime] in
theorem factor_tiny (h : Source C P) (z : ℕ) :
    Tiny C.n (fun x => timeFactor (P x).len (fee (C.n x) z)) :=
  let c := (Tiny.const C.n 32).mul (fee_tiny _ z)
  ((c.add (Tiny.const _ 514)).add
    ((Tiny.const _ 889).mul (h.len.short.tiny.add (Tiny.const _ 1)))).add
      ((Tiny.const _ 565).add c)

structure Program (C : Context X) (P : X → Panel α b) (hb : 0 < b.batches) where
  code : Ram.Code
  K : ℕ
  min : 45 ≤ K
  exponent : ℕ
  run : ∀ {x B s D m}, C.fence x=K → Runway P C x B s D K →
    point B s D C x m → m 0 = (B:ℤ) → Safe D B m → Placed (P x) hb K s →
    Achieves D code m (((P x).tally+1)*fee (C.n x) exponent) fun n =>
      n 17=(P x).value ∧ Safe D B n ∧ quiet B s m n

theorem compile (h : Source C P) (low : C.first ≤ 40) (free : Independent C)
    (hb : 0 < b.batches) : Nonempty (Program C P hb) := by
  obtain ⟨prep,a,hs⟩ := supply h low
  obtain ⟨count,v,hc⟩ := (session_feed h hb).trial low (session_ind _ free)
  obtain ⟨w,hw⟩ := h.cap
  let K := a+v+w+45
  obtain ⟨e,he⟩ := factor_tiny h K
  refine ⟨score K prep count,K,by unfold K;omega,e,?_⟩
  intro x B s D m fix r pos base ok space
  have cap := hw x D.limit ((raised (size_two (C.n x)) (by unfold K;omega : w ≤ K)).trans r.word)
  obtain ⟨u,t₀,r₀,c₀,cur,f₀,keep⟩ := start_run r hs (by unfold K;omega) base ok pos
  have q := all_levels r cap free (Counts.grow hc (by unfold K;omega))
    (by rw [fix];exact space) cur f₀ (r.stable _ _ pos keep)
  rw [fix] at q
  obtain ⟨y,t₁,r₁,c₁,f17,fy,ky⟩ := q
  refine ⟨_,_,r₀.seq r₁,?_,f17,fy,keep.trans ky⟩
  refine (le_trans ?_ (total_le (P x).len (P x).tally (fee (C.n x) K))).trans
    (Nat.mul_le_mul_left _ (he x))
  unfold totalTime;omega

end Host
end Word3.Probe.Link
