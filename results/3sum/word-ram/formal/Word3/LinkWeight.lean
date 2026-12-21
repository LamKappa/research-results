import Word3.LinkRegs

/-! The nonnegative tally is scaled using one multiplication and one
addition per level. Every intermediate is bounded by the running total
or by the charged direct powers. -/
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

variable {u : ℕ}

structure Middle (P : Panel α b) (B j u : ℕ) (m : Store) : Prop where
  base : m 0=B
  level : m 15=j
  total : m 17=u
  weight : m 18=((2^(P.len-j):ℕ):ℤ)
  one : m 19=1
  power : m 20=((2^j:ℕ):ℤ)
  phases : m 21=P.phases

theorem accumulate (r : Runway P C x B s D z) (cap : Cap (P x) D.limit)
    (hj : j ≤ (P x).len) (a : Middle (P x) B j u m) (ok : Safe D B m)
    (count : m (B+19) = (P x).amount hj)
    (cost : u+(P x).amount hj*2^((P x).len-j) ≤ D.limit) :
    Achieves D endLevel m 480 fun n =>
      Regs (P x) B j (u+(P x).amount hj*2^((P x).len-j)) n ∧ Safe D B n ∧ quiet B s m n := by
  let v := u+(P x).amount hj*2^((P x).len-j)
  let w := 2^((P x).len-j)
  have hc : u+(P x).amount hj*w ≤ D.limit := cost
  obtain ⟨lo,hs,hw⟩ := r.area
  have := r.fence
  have := r.top
  have := r.low
  obtain ⟨pow,dbl,_⟩ := cap.levels hj
  have hm : (P x).amount hj ≤ D.limit := (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (n:=(P x).len-j) (by decide : 0<2))).trans ((Nat.le_add_left ..).trans cost)
  have hw18 : m 18 = (w:ℤ) := a.weight
  have ww : w+w ≤ D.limit := dbl
  have val : Expr D m newTotal (v:ℤ) := by
    have hv : m 17 + m 18 * m (B+19) = (v:ℤ) := by
      rw [a.total,hw18,count,mul_comm]
      exact (by unfold v w;push_cast;rfl)
    have hi : m 18 * m (B+19) = (((P x).amount hj*w:ℕ):ℤ) := by
      rw [hw18,count,mul_comm,Int.natCast_mul]
    simp only [Expr,newTotal,slot,Relocate.addr,Term.Ready,Term.External,Term.val,Op.eval,
      a.base,SafeIndex,show ((B:ℤ)+(↑(19:ℕ):ℤ)).toNat = B+19 by omega,Int.natAbs_natCast]
    have he := a.total
    have hb : v ≤ D.limit := cost
    rw [hv,hi,he,hw18,count]
    exact ⟨by simp only [Int.natAbs_natCast];omega,rfl⟩
  have r1 := T.assign_ok (i:=17) val.1
    (by simp [T,Temp.span,Term.height,newTotal,slot,Relocate.addr];omega) (by omega)
  rw [val.2] at r1
  let y := Ram.set m 17 (v:ℤ)
  have y18 : y 18 = (w:ℤ) := (set_ne _ _ (by decide : 18 ≠ 17)).trans hw18
  have he : Expr D y double ((w+w:ℕ):ℤ) := by
    simp only [Expr,double,Term.Ready,Term.External,Term.val,Op.eval,y18,←Int.natCast_add,Int.natAbs_natCast]
    exact ⟨by omega,trivial⟩
  have r2 := T.assign_ok (i:=18) he.1
    (by simp [T,Temp.span,Term.height,double];omega) (by omega)
  rw [he.2] at r2
  let q := Ram.set y 18 ((w+w:ℕ):ℤ)
  have q20 : q 20 = ((2^j:ℕ):ℤ) := by simp [q,y,Ram.set,a.power]
  have hq : Expr D q half ((2^j/2:ℕ):ℤ) := by
    simp only [Expr,half,Term.Ready,Term.External,Term.val,Op.eval,q20,
      show (2:ℤ) ≠ 0 by decide,ite_false,Int.natAbs_natCast]
    have hh : (((2^j:ℕ):ℤ)/2) = ((2^j/2:ℕ):ℤ) :=
      (Int.natCast_ediv (2^j) 2).symm
    rw [hh,Int.natAbs_natCast]
    exact ⟨by omega,rfl⟩
  have r3 := T.assign_ok (i:=20) hq.1
    (by simp [T,Temp.span,Term.height,half];omega) (by omega)
  rw [hq.2] at r3
  obtain ⟨n,t,run,ht,k⟩ := (r1.seq (r2.seq r3)).exec
  have e (i : ℕ) (hi : i<2 ∨ 9 ≤ i) (h₁ : i ≠ 17) (h₂ : i ≠ 18) (h₃ : i ≠ 20) :
      n i=m i :=
    (k _ hi).trans ((set_ne _ _ h₃).trans ((set_ne _ _ h₂).trans (set_ne _ _ h₁)))
  refine ⟨_,_,run,?_,⟨(e _ (by decide) (by decide) (by decide) (by decide)).trans a.base,
    (e _ (by decide) (by decide) (by decide) (by decide)).trans a.level,?_,?_,
    (e _ (by decide) (by decide) (by decide) (by decide)).trans a.one,
    (k _ (.inr (by decide))).trans (set_same ..),
    (e _ (by decide) (by decide) (by decide) (by decide)).trans a.phases⟩,?_,?_⟩
  · simp only [Term.charge,newTotal,double,half,slot,Relocate.addr] at ht
    omega
  · exact (k _ (.inr (by decide))).trans ((set_ne _ _ (by decide : 17≠20)).trans
      ((set_ne _ _ (by decide : 17≠18)).trans (set_same ..)))
  · have hg : (((w+w):ℕ):ℤ) = 2^((P x).len+1-j) := by
      rw [show (P x).len+1-j=(P x).len-j+1 by omega,pow_succ]
      unfold w
      push_cast
      ring
    exact (k _ (.inr (by decide))).trans
      ((set_ne _ _ (by decide : 18≠20)).trans ((set_same ..).trans hg))
  · intro i
    rw [view,e _ (by omega) (by omega) (by omega) (by omega)]
    exact ok i
  · exact fun _ hi _ _ => e _ (.inr hi) (by omega) (by omega) (by omega)

end Host
end Word3.Probe.Link
