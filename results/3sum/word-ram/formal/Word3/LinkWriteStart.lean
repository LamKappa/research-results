import Word3.LinkWriteHeader

/-! The first emitted instruction already uses bounded addresses.
The preloaded result is preserved through the computation of every
loop bound and the start pointer of the scratch directory. -/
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
variable {P : X → Panel α b} {Y : Type} {E : Context Y} {π : Y → X}
variable {S : (x : X) → Array (P x).Cell}
  {fa fb : X → α → ℤ} {δ : X → ℕ} {hb : 0 < b.batches}
namespace Host
open Ram.Relocate
variable {x : X} {B s z i j K M : ℕ} {D : Device} {m n origin : Store}
    {body : ℕ → Ram.Code}

variable {level size : X → ℕ} {config : Ram.Code}

def writeStart (K : ℕ) (config : Ram.Code) := Ram.Code.seq (translate config) (readPlan K)

omit [Fact p.Prime] in
theorem write_start (r : Runway P C x B s D z)
    (prep : runBatch C (writeArgs P level size) 40 config z)
    (hi : K+size x ≤ s) (hf : C.fence x ≤ K)
    (base : m 0=B) (ok : Safe D B m) (pos : point B s D C x m) :
    Achieves D (writeStart K config) m (32*fee (C.n x) z+408) fun n =>
      Live C x D B s (level x) n ∧ n 16=(P x).extent (level x) ∧ n 19=1 ∧
      n 21=((K+size x:ℕ):ℤ) ∧ Safe D B n ∧ quiet B s m n ∧
      (∀ i ≥ K, view B n i=view B m i) := by
  obtain ⟨u,t,rn,ht,hu,fu,w,keep⟩ := simulate r.area base ok
    (prep z le_rfl x _ _ (r.enough m) pos ok)
  simp only [writeArgs,Writes] at w
  obtain ⟨q,t',rn',ht',h0,h15,h16,h19,h21,fq,kq,eq⟩ :=
    read_plan r hi (hu.1.trans base) fu w.1 w.2.1 w.2.2.1 w.2.2.2.1
  have quiet := hu.quiet.trans kq
  exact ⟨_,_,rn.seq rn',by omega,⟨r.stable _ _ pos quiet,h0,h15⟩,h16,h19,h21,fq,quiet,
    fun _ hj => (eq _ (Nat.le_add_right _ _)).trans (keep _ (.inr (hf.trans hj)))⟩

variable {g : ℕ}

theorem grow_relative (h : Relative (session C P) (choice hb P)
    (fun y => S y.1) (fun y => fa y.1) (fun y => fb y.1) (fun y => δ y.1) body g)
    (hz : g ≤ z) :
    Relative (session C P) (choice hb P)
      (fun y => S y.1) (fun y => fa y.1) (fun y => fb y.1) (fun y => δ y.1) body z := by
  intro K x D m hf hk ok data fit base lo hi h24 cells dis initial held room
  exact (h K x D m hf hk (ok.into hz) data fit base lo hi h24 cells dis initial held room).le
    (Nat.mul_le_mul_left _ (fee_mono _ hz))

omit [Fact p.Prime] in
theorem grow_batch (h : runBatch C (writeArgs P level size) 40 config g) (hz : g ≤ z) :
    runBatch C (writeArgs P level size) 40 config z :=
  fun a ha => h a (hz.trans ha)

end Host
end Word3.Probe.Link
