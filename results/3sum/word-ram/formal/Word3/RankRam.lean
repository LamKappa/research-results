import Word3.RankPrepared
import Word3.Machine

/-!
A fixed short-word instruction tree for applying a tabulated row to one
digit vector. Registers 0,1 are starting addresses, 2 is the length, 3 the
result, and 4 through 8 are scratch. The two read-only spans may overlap.
All reads, modular arithmetic, pointer changes and control are charged.
-/

namespace Word3.Rank.DotRam
open Word3.Ram
variable {p d r s w a b : ℕ} [hp : Fact p.Prime] {I m : Store}

def body : Code :=
  .seq (.atom (.load 4 0))
  (.seq (.atom (.load 5 1))
  (.seq (.atom (.bin 4 .mul 4 5))
  (.seq (.atom (.bin 3 .add 3 4))
  (.seq (.atom (.bin 3 .mod 3 7))
  (.seq (.atom (.bin 0 .add 0 8))
  (.seq (.atom (.bin 1 .add 1 8))
        (.atom (.bin 2 .sub 2 8))))))))

def code (p : ℕ) : Code :=
  .seq (.atom (.const 3 0))
  (.seq (.atom (.const 7 p))
  (.seq (.atom (.const 8 1))
        (.loop 2 body)))

structure Registers (m : Store) (a b d : ℕ) (z : ZMod p) : Prop where
  left : m 0 = a
  right : m 1 = b
  count : m 2 = d
  acc : m 3 = z.val
  modulus : m 7 = p
  one : m 8 = 1

def Block (m : Store) (a : ℕ) (x : Dig p d) : Prop :=
  ∀ i, m (a+i.val) = (x i).val

def Stable (m m' : Store) : Prop := ∀ i, 9 ≤ i → m' i = m i

theorem Stable.trans {m' m'' : Store} (h : Stable m m') (h' : Stable m' m'') : Stable m m'' :=
  fun i hi => (h' i hi).trans (h i hi)

theorem Stable.update {m' : Store} (h : Stable m m') (i : ℕ) (hi : i < 9) (v : ℤ) :
    Stable m (set m' i v) :=
  fun j hj => (set_ne _ _ (by omega)).trans (h j hj)

omit hp in
theorem Stable.block {m' : Store} {x : Dig p d} (h : Stable m m')
    (ha : 9 ≤ a) (hx : Block m a x) : Block m' a x :=
  fun i => (h _ (by omega)).trans (hx i)

omit hp in
theorem Block.tail {x : Dig p (d+1)} (hx : Block m a x) :
    Block m (a+1) (Fin.tail x : Dig p d) := by
  intro i
  rw [show a+1+i.val = a+i.succ.val by simp; omega]
  exact hx i.succ

theorem Block.head {x : Dig p (d+1)} (hx : Block m a x) : m a = (x 0).val := by
  simpa using hx 0

theorem atom_value {i : Instr} {z : ℤ} (ha : i.access s r m)
    (hv : i.value I m = z) (hz : z.natAbs ≤ w) :
    Run I r s w (.atom i) m (set m (i.dest m) z) 16 := by
  have hw : (i.value I m).natAbs ≤ w := by rw [hv];exact hz
  have hr : Run I r s w (.atom i) m (i.step I m) 16 := Run.atom ha hw
  simpa only [Instr.step,hv] using hr

theorem width (x y z : ZMod p) : z.val + x.val*y.val ≤ p*p := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt z
  calc
    _ ≤ p + x.val*p := Nat.add_le_add hz.le (Nat.mul_le_mul_left _ hy.le)
    _ = (x.val+1)*p := by rw [Nat.succ_mul,add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hx

theorem reduced (x y z : ZMod p) :
    ((z.val : ℤ) + ↑x.val * ↑y.val) % (p : ℤ) = ↑(z + x*y).val := by
  rw [← ZMod.val_intCast]
  simp

theorem prime_width (h : p*p ≤ w) : p ≤ w :=
  (Nat.le_mul_of_pos_right p hp.out.pos).trans h

theorem body_run {x y z : ZMod p} (hs : s ≤ w) (hw : p*p ≤ w)
    (ha : 9 ≤ a) (hb : 9 ≤ b) (ha' : a+d+1 ≤ s) (hb' : b+d+1 ≤ s)
    (hm : Registers m a b (d+1) z) (hx : m a = x.val) (hy : m b = y.val) :
    ∃ out, Run I r s w body m out 135 ∧ Stable m out ∧
      Registers out (a+1) (b+1) d (z+x*y) := by
  let m1 := set m 4 x.val
  let m2 := set m1 5 y.val
  let m3 := set m2 4 (↑x.val * ↑y.val)
  let m4 := set m3 3 ((z.val : ℤ) + ↑x.val * ↑y.val)
  let m5 := set m4 3 (z+x*y).val
  let m6 := set m5 0 (↑(a+1) : ℤ)
  let m7 := set m6 1 (↑(b+1) : ℤ)
  let m8 := set m7 2 d
  have hpw := prime_width hw
  have hxw := ZMod.val_lt x
  have hyw := ZMod.val_lt y
  have hzw := ZMod.val_lt (z+x*y)
  have hprod := width x y z
  have step1 : Run I r s w (.atom (.load 4 0)) m m1 16 := by
    refine atom_value (i := .load 4 0) (z := ↑x.val) ?_ ?_ ?_
    · simp [Instr.access,hm.left];omega
    · simp [Instr.value,hm.left,hx]
    · rw [Int.natAbs_natCast];omega
  have step2 : Run I r s w (.atom (.load 5 1)) m1 m2 16 := by
    refine atom_value (i := .load 5 1) (z := ↑y.val) ?_ ?_ ?_
    · simp [Instr.access,m1,Ram.set,hm.right];omega
    · have hread : m1 b = ↑y.val := (set_ne m _ (show b ≠ 4 by omega)).trans hy
      have haddr : m1 1 = ↑b := (set_ne m _ (by decide : (1:ℕ) ≠ 4)).trans hm.right
      simp [Instr.value,haddr,hread]
    · rw [Int.natAbs_natCast];omega
  have step3 : Run I r s w (.atom (.bin 4 .mul 4 5)) m2 m3 16 := by
    refine atom_value (i := .bin 4 .mul 4 5) (z := ↑x.val * ↑y.val) ?_ ?_ ?_
    · simp [Instr.access];omega
    · simp [Instr.value,Op.eval,m2,m1,Ram.set]
    · rw [← Int.natCast_mul,Int.natAbs_natCast];omega
  have step4 : Run I r s w (.atom (.bin 3 .add 3 4)) m3 m4 16 := by
    refine atom_value (i := .bin 3 .add 3 4) (z := ↑z.val + ↑x.val * ↑y.val) ?_ ?_ ?_
    · simp [Instr.access];omega
    · simp [Instr.value,Op.eval,m3,m2,m1,Ram.set,hm.acc]
    · rw [← Int.natCast_mul,← Int.natCast_add,Int.natAbs_natCast];omega
  have step5 : Run I r s w (.atom (.bin 3 .mod 3 7)) m4 m5 16 := by
    refine atom_value (i := .bin 3 .mod 3 7) (z := ↑(z+x*y).val) ?_ ?_ ?_
    · simp [Instr.access];omega
    · simpa [Instr.value,Op.eval,m4,m3,m2,m1,Ram.set,hm.modulus,hp.out.ne_zero] using reduced x y z
    · rw [Int.natAbs_natCast];omega
  have step6 : Run I r s w (.atom (.bin 0 .add 0 8)) m5 m6 16 := by
    refine atom_value (i := .bin 0 .add 0 8) (z := ↑(a+1)) ?_ ?_ ?_
    · simp [Instr.access];omega
    · simp [Instr.value,Op.eval,m5,m4,m3,m2,m1,Ram.set,hm.left,hm.one]
    · rw [Int.natAbs_natCast];omega
  have step7 : Run I r s w (.atom (.bin 1 .add 1 8)) m6 m7 16 := by
    refine atom_value (i := .bin 1 .add 1 8) (z := ↑(b+1)) ?_ ?_ ?_
    · simp [Instr.access];omega
    · simp [Instr.value,Op.eval,m6,m5,m4,m3,m2,m1,Ram.set,hm.right,hm.one]
    · rw [Int.natAbs_natCast];omega
  have step8 : Run I r s w (.atom (.bin 2 .sub 2 8)) m7 m8 16 := by
    refine atom_value (i := .bin 2 .sub 2 8) (z := ↑d) ?_ ?_ ?_
    · simp [Instr.access];omega
    · simp [Instr.value,Op.eval,m7,m6,m5,m4,m3,m2,m1,Ram.set,hm.count,hm.one]
    · rw [Int.natAbs_natCast];omega
  refine ⟨m8,.seq step1 (.seq step2 (.seq step3 (.seq step4
    (.seq step5 (.seq step6 (.seq step7 step8)))))),?_,?_⟩
  · have h0 : Stable m m := fun _ _ => rfl
    exact ((((((((h0.update 4 (by decide) _).update 5 (by decide) _).update 4 (by decide) _).update
      3 (by decide) _).update 3 (by decide) _).update 0 (by decide) _).update 1 (by decide) _).update
      2 (by decide) _)
  · constructor <;> simp [m8,m7,m6,m5,m4,m3,m2,m1,Ram.set,hm.modulus,hm.one]


theorem loop_run (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p*p ≤ w)
    (x y : Dig p d) (z : ZMod p) (ha : 9 ≤ a) (hb : 9 ≤ b)
    (ha' : a+d ≤ s) (hb' : b+d ≤ s) (hm : Registers m a b d z)
    (hx : Block m a x) (hy : Block m b y) :
    ∃ out, Run I r s w (.loop 2 body) m out (139*d+3) ∧ Stable m out ∧
      Registers out (a+d) (b+d) 0 (z + ∑ i, x i * y i) := by
  induction d generalizing m a b z with
  | zero =>
    refine ⟨m,.stop (by omega) (by simpa using hm.count),fun _ _ => rfl,?_⟩
    simpa using hm
  | succ d ih =>
    obtain ⟨m',run,stable,reg⟩ := body_run (I := I) (r := r) hs hw ha hb (by omega) (by omega)
      hm hx.head hy.head
    obtain ⟨out,run',stable',reg'⟩ := ih (Fin.tail x) (Fin.tail y) (z+x 0*y 0)
      (by omega) (by omega) (by omega) (by omega) reg
      (stable.block (by omega) hx.tail) (stable.block (by omega) hy.tail)
    refine ⟨out,?_,stable.trans stable',?_⟩
    · rw [show 139*(d+1)+3 = 135+(139*d+3)+4 by omega]
      exact .next (by omega) (by rw [hm.count];omega) run run'
    · rw [Fin.sum_univ_succ, ← add_assoc z, show a+(d+1) = a+1+d by omega,
        show b+(d+1) = b+1+d by omega]
      exact reg'

theorem execute_state (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p*p ≤ w)
    (x y : Dig p d) (ha : 9 ≤ a) (hb : 9 ≤ b)
    (ha' : a+d ≤ s) (hb' : b+d ≤ s) (m0 : m 0 = a) (m1 : m 1 = b) (m2 : m 2 = d)
    (hx : Block m a x) (hy : Block m b y) :
    ∃ out, Run I r s w (code p) m out (139*d+54) ∧ Stable m out ∧
      Registers out (a+d) (b+d) 0 (∑ i, x i * y i) := by
  let u := set m 3 0
  let v := set u 7 p
  let t := set v 8 1
  have run1 : Run I r s w (.atom (.const 3 0)) m u 16 :=
    atom_value (i := .const 3 0) (by unfold Instr.access;omega) rfl (by simp)
  have run2 : Run I r s w (.atom (.const 7 p)) u v 16 :=
    atom_value (i := .const 7 p) (by unfold Instr.access;omega) rfl
      (by simp; exact prime_width hw)
  have run3 : Run I r s w (.atom (.const 8 1)) v t 16 :=
    atom_value (i := .const 8 1) (by unfold Instr.access;omega) rfl (by simp; omega)
  have h0 : Stable m m := fun _ _ => rfl
  have ht : Stable m t :=
    ((h0.update 3 (by decide) _).update 7 (by decide) _).update 8 (by decide) _
  have reg : Registers t a b d (0 : ZMod p) := by
    constructor <;> simp [t,v,u,Ram.set,m0,m1,m2]
  obtain ⟨out,run,stable,reg'⟩ := loop_run I r hs hw x y 0 ha hb ha' hb' reg
    (ht.block ha hx) (ht.block hb hy)
  refine ⟨out,?_,ht.trans stable,by simpa using reg'⟩
  rw [show 139*d+54 = 16+(16+(16+(139*d+3)+1)+1)+1 by omega]
  exact .seq run1 (.seq run2 (.seq run3 run))


theorem execute (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p*p ≤ w)
    (x y : Dig p d) (ha : 9 ≤ a) (hb : 9 ≤ b)
    (ha' : a+d ≤ s) (hb' : b+d ≤ s) (m0 : m 0 = a) (m1 : m 1 = b) (m2 : m 2 = d)
    (hx : Block m a x) (hy : Block m b y) :
    ∃ out, Run I r s w (code p) m out (139*d+54) ∧ Stable m out ∧
      out 3 = ↑(∑ i, x i * y i).val := by
  obtain ⟨out,run,hst,hreg⟩ := execute_state I r hs hw x y ha hb ha' hb' m0 m1 m2 hx hy
  exact ⟨out,run,hst,hreg.acc⟩

theorem code_size (p : ℕ) : (code p).size = p+179 := by
  simp [code,body,Code.size,Instr.size]
  omega

def wordVector (p d K : ℕ) [Fact p.Prime] (i : Index p d K) : Dig p d :=
  Rows.read (Rows.coefficients (degree_pos p d K) (Vector.ofFn (selectedModulus p d K))
    (Vector.ofFn i.1) (Vector.ofFn i.2) d).1

theorem execute_menu (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p*p ≤ w)
    (x : Dig p d) (K : ℕ) (i : Index p d K) (ha : 9 ≤ a) (hb : 9 ≤ b)
    (ha' : a+d ≤ s) (hb' : b+d ≤ s) (m0 : m 0 = a) (m1 : m 1 = b) (m2 : m 2 = d)
    (hx : Block m a x) (hy : Block m b (wordVector p d K i)) :
    ∃ out, Run I r s w (code p) m out (139*d+54) ∧ Stable m out ∧
      out 3 = ↑((menu p d K i) x).val := by
  obtain ⟨out,hr,hst,hz⟩ := execute I r hs hw x _ ha hb ha' hb' m0 m1 m2 hx hy
  refine ⟨out,hr,hst,?_⟩
  rw [← Rows.evaluated_eq]
  change out 3 = ↑(Rows.dot x (wordVector p d K i)).1.val
  rw [Rows.dot_value]
  exact hz

end Word3.Rank.DotRam
