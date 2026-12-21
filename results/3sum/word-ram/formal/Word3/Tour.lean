import Word3.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A descending sweep, with a potentially different time charge for
each body invocation. The logical start store never enters the machine. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C E H : Context X} {x : X} {D : Device} {m u v : Store}
    {a b k w n : ℕ} {L N F : X → ℕ}

structure Tour (C : Context X) (N : X → ℕ) where
  state : X → Device → Store → ℕ → Store → Prop
  change : ∀ {x D m i y z}, state x D m i y →
    Keep y z C.first (C.fence x) → state x D m i z
  start : ∀ {x D m y}, C.ready x D m → Keep m y C.first (C.fence x) → state x D m (N x) y

namespace Tour
abbrev Index (N : X → ℕ) := (Counter.Range N) × Store

variable (T : Tour C N)
def stage : Context (Index N) where
  n j := C.n j.1.1
  first := C.first+2
  fence j := C.fence j.1.1
  ready j D u := T.state j.1.1 D j.2 (j.1.2.val+1) u ∧
    u C.first = (j.1.2.val:ℤ) ∧ u (C.first+1) = 1
  stable := by
    rintro j D m u ⟨h,l,r⟩ k
    exact ⟨T.change h (k.expand (by omega) le_rfl),(k _ (.inl (by omega))).trans l,
      (k _ (.inl (by omega))).trans r⟩

def next : Goal (Index N) :=
  fun j D _ u => T.state j.1.1 D j.2 j.1.2.val u ∧ u C.first = (j.1.2.val:ℤ) ∧ u (C.first+1)=1

theorem index (h : Bound C.n N) :
    NatFast T.stage (fun j => j.1.2.val) := by
  obtain ⟨k,hk⟩ := h
  exact NatFast.reg _ C.first (by simp [stage]) (fun g => g.2.1)
    ⟨k,fun j => j.1.2.isLt.le.trans (hk _)⟩

theorem inside (h : ∀ {x D m i y}, T.state x D m i y → C.ready x D y) :
    Embeds T.stage C (fun j => j.1.1) :=
  ⟨fun _ => rfl,by simp [stage],fun _ => rfl,fun t => h t.1⟩

structure Live (T : Tour C N) (x : X) (D : Device) (m : Store) (i : ℕ) (u : Store) :
    Prop where
  state : T.state x D m i u
  left : i ≤ N x
  index : u C.first = (i:ℤ)
  one : u (C.first+1) = 1
  fits : Fits D.limit u

def reduce (a : ℕ) := Code.atom (.bin a .sub a (a+1))
def program (a : ℕ) (p q : Code) :=
  Code.seq p (.seq (.atom (.const (a+1) 1)) (.loop a (.seq (reduce a) q)))

theorem tick {i : ℕ} (r : Init C x D m a w) (big : C.first+2 ≤ a)
    (live : T.Live x D m (i+1) u) :
    let y := set u C.first (i:ℤ)
    Run D.input D.length D.words D.limit (reduce C.first) u y 16 ∧
      T.stage.ready (⟨x,⟨i,live.left⟩⟩,m) D y := by
  let p := C.first
  have hs : p+1 < D.words := r.addr (by unfold p;omega)
  have h : (Instr.bin p .sub p (p+1)).value D.input u = (i:ℤ) := by
    simp [Instr.value,Op.eval,p,live.index,live.one]
  have c := live.fits C.first
  rw [live.index,Int.natAbs_natCast] at c
  have hv : ((Instr.bin p .sub p (p+1)).value D.input u).natAbs ≤ D.limit := by
    rw [h,Int.natAbs_natCast];omega
  have act := Run.atom (show (Instr.bin p .sub p (p+1)).access D.words D.length u by
    simp [Instr.access];omega) hv
  refine ⟨?_,T.change live.state (Keep.store _ _ le_rfl (show C.first < C.fence x by have := r.room;omega)),
    set_same ..,(set_ne _ _ (by omega)).trans live.one⟩
  simpa only [reduce,Instr.step,Instr.dest,h,p] using act

end Tour
end Word3.Ram
