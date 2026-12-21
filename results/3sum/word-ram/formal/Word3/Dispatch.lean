import Word3.Fallback
import Mathlib.Tactic.Positivity

/-! The finite direct branch is selected by the length word before
doing any projection or updating any count. The selected branch is
entered with exactly the all-zero initial workspace. -/
namespace Word3
namespace Ram
variable {I m n : Store} {r s w w' t : ℕ} {a : Code}

theorem Run.raise_cap (h : Run I r s w a m n t) (le : w ≤ w') :
    Run I r s w' a m n t := by
  induction h with
  | skip => exact .skip
  | atom addr size => exact .atom addr (size.trans le)
  | seq _ _ ia ib => exact .seq ia ib
  | test h _ ih => exact .test h ih
  | stop h e => exact .stop h e
  | next h e _ _ ia ib => exact .next h e ia ib

end Ram

namespace Entry
open Ram

def clear := Code.seq (.atom (.const 0 0)) (.atom (.const 1 0))
def gate (threshold : ℕ) (a b : Code) :=
  Code.seq (.atom (.input 0 0))
    (.seq (.atom (.const 1 threshold)) (.seq (.atom (.bin 0 .lt 0 1))
      (.test 0 (.seq clear a) (.seq clear b))))

theorem branch {x : Instance} {n s w u t : ℕ} {a b : Code} {out : Store}
    (hs : 2 ≤ s) (hn : n ≤ w) (hu : u ≤ w)
    (h : Run (x.tape n) (inputWords n) s w (if u ≤ n then a else b) zero out t) :
    Run (x.tape n) (inputWords n) s w (gate u a b) zero out (t+88) := by
  let z : ℤ := if (n : ℤ) < (u : ℤ) then 1 else 0
  let r := Ram.set zero 0 n
  let q := Ram.set r 1 u
  let m := Ram.set q 0 z
  let v := Ram.set m 0 0
  have r₀ : Run (x.tape n) (inputWords n) s w (.atom (.input 0 0)) zero r 16 :=
    .atom ⟨by omega,by omega,by simp [zero],by simp [zero,inputWords]⟩
      (by simp [Instr.value,zero,Instance.tape,hn])
  have r₁ : Run (x.tape n) (inputWords n) s w (.atom (.const 1 u)) r q 16 :=
    .atom (show 1<s by omega) (by simpa [Instr.value] using hu)
  have r₂ : Run (x.tape n) (inputWords n) s w (.atom (.bin 0 .lt 0 1)) q m 16 := by
    have hlt : (Instr.bin 0 .lt 0 1).value (x.tape n) q = z := by
      simp [Instr.value, q, r, Ram.set, Op.eval, z]
    have ha : Instr.access s (inputWords n) q (.bin 0 .lt 0 1) :=
      ⟨by omega,by omega,by omega⟩
    have hv : ((Instr.bin 0 .lt 0 1).value (x.tape n) q).natAbs ≤ w := by
      rw [hlt]; unfold z; split <;> simp; omega
    have he : (Instr.bin 0 .lt 0 1).step (x.tape n) q = m := by
      rw [Instr.step,hlt];rfl
    rw [← he]
    exact .atom ha hv
  have hzero : Ram.set v 1 0 = zero := by
    funext j
    by_cases hj : j = 1 <;> by_cases hh : j=0 <;> simp [v,m,q,r,Ram.set,zero,hj,hh]
  have hc : Run (x.tape n) (inputWords n) s w clear m zero 33 := by
    rw [← hzero]
    have r0 : Run (x.tape n) (inputWords n) s w (.atom (.const 0 0)) m v 16 :=
      .atom (show 0 < s by omega) (Nat.zero_le _)
    have r1 : Run (x.tape n) (inputWords n) s w (.atom (.const 1 0)) v (Ram.set v 1 0) 16 :=
      .atom (show 1 < s by omega) (Nat.zero_le _)
    exact .seq r0 r1
  have hh : Run (x.tape n) (inputWords n) s w (.test 0 (.seq clear a) (.seq clear b)) m out
      (33+t+1+3) := by
    apply Run.test (by omega)
    have hg : m 0 = 0 ↔ u ≤ n := by
      simp [m,z]
    simp only [hg, ← apply_ite (Code.seq clear)]
    exact .seq hc h
  rw [show t+88=16+(16+(16+(33+t+1+3)+1)+1)+1 by omega]
  exact .seq r₀ (.seq r₁ (.seq r₂ hh))

end Entry
end Word3
