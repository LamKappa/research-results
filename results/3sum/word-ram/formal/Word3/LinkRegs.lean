import Word3.LinkStage

/-! The level controller reuses seven registers. The direct power
counts downward while its weight doubles. Zero after the last division
is used only as a final register value. -/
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

variable {P₀ : Panel α b} {u g h N : ℕ}

structure Regs (P : Panel α b) (B j u : ℕ) (m : Store) : Prop where
  base : m 0=B
  level : m 15=j
  total : m 17=u
  weight : m 18=2^(P.len+1-j)
  one : m 19=1
  power : m 20=((2^j/2:ℕ):ℤ)
  phases : m 21=P.phases

structure Cap (P : Panel α b) (w : ℕ) : Prop where
  total : P.value ≤ w
  power : 2^(P.len+1) ≤ w
  phases : P.phases ≤ w
  rows : ∀ j ≤ P.len, P.extent j ≤ w

omit [Fact p.Prime] in
theorem Regs.prev (a : Regs P₀ B (j+1) u m) :
    m 20 = ((2^j:ℕ):ℤ) ∧ m 18 = ((2^(P₀.len-j):ℕ):ℤ) := by
  rw [a.power,a.weight,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
  simp

def decrease := Term.op .sub (.reg 15) (.reg 19)
def upper := Term.op .mul (.op .sub (.reg 20) (.reg 19)) (.reg 21)
def beginLevel := Ram.Code.seq (T.assign 15 decrease)
  (.seq (T.assign 16 upper) (T.store (Relocate.addr 19) (.constant 0)))
def newTotal := Term.op .add (.reg 17) (.op .mul (.reg 18) (slot 19))
def double := Term.op .add (.reg 18) (.reg 18)
def half := Term.op .div (.reg 20) (.constant 2)
def endLevel := Ram.Code.seq (T.assign 17 newTotal)
  (.seq (T.assign 18 double) (T.assign 20 half))

theorem Cap.levels (h : Cap P₀ N) {j : ℕ} (hj : j≤P₀.len) :
    2^j ≤ N ∧ 2^(P₀.len-j) + 2^(P₀.len-j) ≤ N ∧ j+1 ≤ N := by
  have hp := h.power
  refine ⟨(Nat.pow_le_pow_right (by decide) (by omega : j ≤ P₀.len+1)).trans hp,?_,
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide)
      (by omega : j+1 ≤ P₀.len+1)).trans hp)⟩
  rw [←two_mul,←pow_succ']
  exact (Nat.pow_le_pow_right (by decide) (by omega : P₀.len-j+1 ≤ P₀.len+1)).trans hp

theorem stage_start (r : Runway P C x B s D z) (cap : Cap (P x) D.limit)
    (hj : j ≤ (P x).len) (a : Regs (P x) B (j+1) u m) (ok : Safe D B m) :
    Achieves D beginLevel m 400 fun n =>
      (n 0=B ∧ n 15=j ∧ n 16=(P x).extent j ∧ n (B+19)=0 ∧ Safe D B n ∧
        (∀ i ≥ 9, i ≠ 15 → i ≠ 16 → i ≠ B+19 → n i=m i)) := by
  obtain ⟨lo,hs,hw⟩ := r.area
  have hh := r.fence
  have he := r.top
  have hp := r.low
  obtain ⟨pow,_,level⟩ := cap.levels hj
  have hd : Expr D m decrease (j:ℤ) := by
    simp [Expr,decrease,Term.Ready,Term.External,Term.val,Op.eval,a.level,a.one]
    omega
  have r1 := T.assign_ok (i:=15) hd.1
    (by simp [T,Temp.span,Term.height,decrease];omega) (by omega)
  rw [hd.2] at r1
  let n := Ram.set m 15 (j:ℤ)
  have u20 : n 20 = ((2^j:ℕ):ℤ) := (set_ne _ _ (by decide : 20 ≠ 15)).trans a.prev.1
  have u21 : n 21 = (P x).phases := (set_ne _ _ (by decide : 21 ≠ 15)).trans a.phases
  have u19 : n 19 = 1 := (set_ne _ _ (by decide : 19 ≠ 15)).trans a.one
  have u' := cap.phases
  have hb := cap.rows _ hj
  have heq : n 20 - n 19 = ((2^j-1:ℕ):ℤ) := by
    rw [u20,u19,Int.natCast_sub (Nat.one_le_pow _ _ (by decide : 0<2))]
    simp
  have hv : Expr D n upper ((P x).extent j:ℤ) := by
    simp only [Expr,upper,Term.Ready,Term.External,Term.val,Op.eval,heq]
    simp only [u20,u21,u19,←Int.natCast_mul,
      Int.natAbs_natCast,Panel.extent]
    simp only [Panel.extent] at hb
    exact ⟨by omega,trivial⟩
  have r2 := T.assign_ok (i:=16) hv.1
    (by simp [T,Temp.span,Term.height,upper];omega) (by omega)
  rw [hv.2] at r2
  let w := Ram.set n 16 ((P x).extent j)
  have wz : w 0 = B := by simp [w,n,Ram.set,a.base]
  have wa : Expr D w (Relocate.addr 19) ((B+19:ℕ):ℤ) := by
    simp [Expr,Relocate.addr,Term.Ready,Term.External,Term.val,Op.eval,wz];omega
  have r3 := T.store_ok wa.1 (e:=.constant 0) (by simp [Term.Ready])
    (by simp [T,Temp.span,Term.height,Relocate.addr];omega)
    (by rw [wa.2];exact ⟨by omega,by rw [Int.toNat_natCast];omega⟩)
  rw [wa.2,Int.toNat_natCast,Term.val] at r3
  obtain ⟨y,t,run,ht,keep⟩ := (r1.seq (r2.seq r3)).exec
  have eo (i : ℕ) (hi : 9 ≤ i) (h1 : i ≠ 15) (h2 : i ≠ 16) (h3 : i ≠ B+19) : y i=m i :=
    (keep _ (.inr hi)).trans ((set_ne _ _ h3).trans ((set_ne _ _ h2).trans (set_ne _ _ h1)))
  have reset : y (B+19)=0 := (keep _ (.inr (by change 9 ≤ _;omega))).trans (set_same ..)
  refine ⟨_,_,run,?_,⟨(keep _ (.inl (by decide))).trans ((set_ne _ _ (by omega)).trans wz),
    ?_,?_,reset,?_,eo⟩⟩
  · simp only [Term.charge,decrease,upper,Relocate.addr] at ht
    omega
  · exact (keep _ (.inr (by decide))).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by decide : 15 ≠ 16)).trans (set_same ..)))
  · exact (keep _ (.inr (by decide))).trans ((set_ne _ _ (by omega)).trans (set_same ..))
  · intro i
    rw [view]
    by_cases hv : B+i=B+19
    · rw [hv,reset];exact Nat.zero_le _
    · rw [eo _ (by omega) (by omega) (by omega) hv];exact ok i

end Host
end Word3.Probe.Link
