import Word3.LinkCorrections

/-! Compute the chosen level, sweep length and first directory address
on RAM without changing an already installed dense result. -/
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

def writeArgs (P : X → Panel α b) (level size : X → ℕ) : List (X → ℤ) :=
  [fun x => level x,fun x => (P x).extent (level x),fun _ => 1,fun x => size x]

omit [Fact p.Prime] in
theorem plan_header (src : Source C P) (low : C.first ≤ 40)
    {level size : X → ℕ} (read : NatFast C level)
    (sel : ∀ x, level x ≤ (P x).len) (mem : NatFast C size) :
    ∃ code c, runBatch C (writeArgs P level size) 40 code c := by
  apply compile_many _ low
  intro f h
  simp only [writeArgs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact read
  · exact src.extent sel read
  · exact Fast.const C 1
  · exact mem

def above (K : ℕ) := Term.op .add (.reg 21) (.constant K)
def readPlan (K : ℕ) :=
  Ram.Code.seq (readWord 15 40)
    (.seq (readWord 16 41) (.seq (readWord 19 42)
      (.seq (readWord 21 43) (T.assign 21 (above K)))))

omit [Fact p.Prime] in
theorem add_base (r : Runway P C x B s D z) (hm : m 21=M) (hi : K+M ≤ s) :
    Achieves D (T.assign 21 (above K)) m 67 fun n =>
      n 21 = ((K+M:ℕ):ℤ) ∧ n 0=m 0 ∧ ∀ j ≥ 9, j ≠ 21 → n j=m j := by
  have := r.low
  have := r.area.space
  have := r.area.short
  have h : Expr D m (above K) ((K+M:ℕ):ℤ) := by
    simp only [Expr,above,Term.Ready,Term.External,Term.val,Op.eval,hm,Int.natAbs_natCast,
      ←Int.natCast_add]
    omega
  have a := T.assign_ok (i:=21) h.1
    (by simp [T,Temp.span,Term.height,above];omega) (by omega)
  rw [h.2] at a
  exact a.exec.imp fun _ q => ⟨(q _ (.inr (by decide))).trans (set_same ..),
    (q _ (.inl (by decide))).trans (set_ne _ _ (by decide)),
    fun _ hi ht => (q _ (.inr hi)).trans (set_ne _ _ ht)⟩

omit [Fact p.Prime] in
theorem read_plan (r : Runway P C x B s D z) (hi : K+M ≤ s)
    (base : m 0=B) (ok : Safe D B m)
    (h40 : m (B+40)=j) (h41 : m (B+41)=(P x).extent j)
    (h42 : m (B+42)=1) (h43 : m (B+43)=M) :
    Achieves D (readPlan K) m 407 fun n =>
      n 0=B ∧ n 15=j ∧ n 16=(P x).extent j ∧ n 19=1 ∧ n 21=((K+M:ℕ):ℤ) ∧
      Safe D B n ∧ quiet B s m n ∧ (∀ i ≥ B, n i=m i) := by
  have := r.low
  obtain ⟨m1,t1,r1,c1,v1,a1,f1,e1⟩ := read_word r base ok (by decide : 40<45) (by decide : 9 ≤ 15) (by decide)
  have h1 : m1 0=B := a1.trans base
  obtain ⟨m2,t2,r2,c2,v2,a2,f2,e2⟩ := read_word r h1 f1 (by decide : 41<45) (by decide : 9 ≤ 16) (by decide)
  have h2 : m2 0=B := a2.trans h1
  obtain ⟨m3,t3,r3,c3,v3,a3,f3,e3⟩ := read_word r h2 f2 (by decide : 42<45) (by decide : 9 ≤ 19) (by decide)
  have h3 : m3 0=B := a3.trans h2
  obtain ⟨m4,t4,r4,c4,v4,a4,f4,e4⟩ := read_word r h3 f3 (by decide : 43<45) (by decide : 9 ≤ 21) (by decide)
  have h4 : m4 0=B := a4.trans h3
  have g1 : m4 15=m (B+40) := (e4 _ (by decide) (by decide)).trans ((e3 _ (by decide) (by decide)).trans ((e2 _ (by decide) (by decide)).trans (v1)))
  have g2 : m4 16=m (B+41) := (e4 _ (by decide) (by decide)).trans ((e3 _ (by decide) (by decide)).trans ((v2).trans (e1 _ (by omega) (by omega))))
  have g3 : m4 19=m (B+42) := (e4 _ (by decide) (by decide)).trans ((v3).trans ((e2 _ (by omega) (by omega)).trans (e1 _ (by omega) (by omega))))
  have g4 : m4 21=m (B+43) := (v4).trans ((e3 _ (by omega) (by omega)).trans ((e2 _ (by omega) (by omega)).trans (e1 _ (by omega) (by omega))))
  obtain ⟨n,t5,r5,c5,l21,a5,e5⟩ := add_base r (g4.trans h43) hi
  have keep (k : ℕ) (hk : 9 ≤ k) (ht : k ≤ 14 ∨ 22 ≤ k) : n k=m k :=
    (e5 _ hk (by omega)).trans ((e4 _ hk (by omega)).trans ((e3 _ hk (by omega)).trans ((e2 _ hk (by omega)).trans (e1 _ hk (by omega)))))
  refine ⟨_,_,r1.seq (r2.seq (r3.seq (r4.seq r5))),by omega,a5.trans h4,
    (e5 _ (by decide) (by decide)).trans (g1.trans h40),
    (e5 _ (by decide) (by decide)).trans (g2.trans h41),
    (e5 _ (by decide) (by decide)).trans (g3.trans h42),l21,?_,
    fun _ h1 h2 _ => keep _ h1 h2,fun _ _ => keep _ (by omega) (by omega)⟩
  intro k
  rw [view,keep _ (by omega) (by omega)]
  exact ok k

end Host
end Word3.Probe.Link
