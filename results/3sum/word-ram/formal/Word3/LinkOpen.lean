import Word3.LinkFirst

/-! Read the computed header and execute every level in caller memory.
The external header and the regions outside the workspace survive. -/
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

omit [Fact p.Prime] in
theorem load_header (r : Runway P C x B s D z)
    (base : m 0 = B) (fit : Safe D B m)
    (h40 : m (B+40) = (((P x).len+1:ℕ):ℤ)) (h41 : m (B+41)=0)
    (h42 : m (B+42)=1) (h43 : m (B+43) = ((2^(P x).len:ℕ):ℤ)) (h44 : m (B+44)=(P x).phases) :
    Achieves D loadHeader m 509 fun n =>
      Regs (P x) B ((P x).len+1) 0 n ∧ Safe D B n ∧ quiet B s m n := by
  have := r.low
  obtain ⟨m1,t1,r1,c1,v1,a1,f1,e1⟩ := read_word r base fit (by decide : 40<45) (by decide : 9 ≤ 15) (by decide)
  have h1 : m1 0=B := a1.trans base
  obtain ⟨m2,t2,r2,c2,v2,a2,f2,e2⟩ := read_word r h1 f1 (by decide : 41<45) (by decide : 9 ≤ 17) (by decide)
  have h2 : m2 0=B := a2.trans h1
  obtain ⟨m3,t3,r3,c3,v3,a3,f3,e3⟩ := read_word r h2 f2 (by decide : 42<45) (by decide : 9 ≤ 18) (by decide)
  have h3 : m3 0=B := a3.trans h2
  obtain ⟨m4,t4,r4,c4,v4,a4,f4,e4⟩ := read_word r h3 f3 (by decide : 42<45) (by decide : 9 ≤ 19) (by decide)
  have h4 : m4 0=B := a4.trans h3
  obtain ⟨m5,t5,r5,c5,v5,a5,f5,e5⟩ := read_word r h4 f4 (by decide : 43<45) (by decide : 9 ≤ 20) (by decide)
  have h5 : m5 0=B := a5.trans h4
  obtain ⟨m6,t6,r6,c6,v6,a6,f6,e6⟩ := read_word r h5 f5 (by decide : 44<45) (by decide : 9 ≤ 21) (by decide)
  have h6 : m6 0=B := a6.trans h5
  have g1 : m6 15=m (B+40) := (e6 _ (by decide) (by decide)).trans ((e5 _ (by decide) (by decide)).trans ((e4 _ (by decide) (by decide)).trans ((e3 _ (by decide) (by decide)).trans ((e2 _ (by decide) (by decide)).trans (v1)))))
  have g2 : m6 17=m (B+41) := (e6 _ (by decide) (by decide)).trans ((e5 _ (by decide) (by decide)).trans ((e4 _ (by decide) (by decide)).trans ((e3 _ (by decide) (by decide)).trans ((v2).trans (e1 _ (by omega) (by omega))))))
  have g3 : m6 18=m (B+42) := (e6 _ (by decide) (by decide)).trans ((e5 _ (by decide) (by decide)).trans ((e4 _ (by decide) (by decide)).trans ((v3).trans ((e2 _ (by omega) (by omega)).trans (e1 _ (by omega) (by omega))))))
  have g4 : m6 19=m (B+42) := (e6 _ (by decide) (by decide)).trans ((e5 _ (by decide) (by decide)).trans ((v4).trans ((e3 _ (by omega) (by omega)).trans ((e2 _ (by omega) (by omega)).trans (e1 _ (by omega) (by omega))))))
  have g5 : m6 20=m (B+43) := (e6 _ (by decide) (by decide)).trans ((v5).trans ((e4 _ (by omega) (by omega)).trans ((e3 _ (by omega) (by omega)).trans ((e2 _ (by omega) (by omega)).trans (e1 _ (by omega) (by omega))))))
  have g6 : m6 21=m (B+44) := (v6).trans ((e5 _ (by omega) (by omega)).trans ((e4 _ (by omega) (by omega)).trans ((e3 _ (by omega) (by omega)).trans ((e2 _ (by omega) (by omega)).trans (e1 _ (by omega) (by omega))))))
  refine ⟨_,_,r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6))))),by omega,⟨h6,g1.trans h40,g2.trans h41,?_,g4.trans h42,?_,g6.trans h44⟩,f6,?_⟩
  · rw [g3,h42,Nat.sub_self,pow_zero]
  · rw [g5,h43,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
  · intro j hj ht _
    exact (e6 _ hj (by omega)).trans ((e5 _ hj (by omega)).trans ((e4 _ hj (by omega)).trans ((e3 _ hj (by omega)).trans ((e2 _ hj (by omega)).trans (e1 _ hj (by omega))))))

def start (config : Ram.Code) := Ram.Code.seq (translate config) loadHeader

omit [Fact p.Prime] in
theorem start_run (r : Runway P C x B s D z) {config : Ram.Code} {c : ℕ}
    (sup : Supplies C P config c) (hz : c ≤ z)
    (base : m 0=B) (ok : Safe D B m) (pos : point B s D C x m) :
    Achieves D (start config) m (32 * fee (C.n x) z + 510) fun n =>
      Regs (P x) B ((P x).len+1) 0 n ∧ Safe D B n ∧ quiet B s m n := by
  obtain ⟨u,t₁,r₁,c₁,hu,fu,hs⟩ := simulate r.area base ok
    (sup z hz x _ _ (r.enough m) pos ok)
  obtain ⟨n,t₂,r₂,c₂,reg,fn',en⟩ :=
    load_header r (hu.1.trans base) fu hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  exact ⟨_,_,r₁.seq r₂,by omega,reg,fn',hu.quiet.trans en⟩

end Host
end Word3.Probe.Link
