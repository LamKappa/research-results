import Word3.Subroutine

/-! Adaptation of Word3.Ram.Relocate. A local port reads the protected
register and array interval of the caller. The compiled code uses an
ordinary RAM load for every such access. -/
set_option autoImplicit false
namespace Word3.Probe.Link.Host
open Ram Ram.Relocate

def line (x : Store) : Store := fun i => x (9+i)

def value : Instr → Term
  | .input _ i => .mem (.op .add (.constant 9) (slot i))
  | a => Relocate.value a

def translate : Code → Code
  | .skip => .skip
  | .atom a => T.store (destination a) (value a)
  | .seq a b => .seq (translate a) (translate b)
  | .test i a b => .seq (check i) (.test 1 (translate a) (translate b))
  | .loop i a => .seq (check i) (.loop 1 (.seq (translate a) (check i)))

variable {D : Device} {B s i t : Nat} {x y m n ref : Store} {a : Instr} {c : Code}

theorem answer (r : Area D B s) (f : Frame B x m) (fit : Fits D.limit m)
    (h : saved B ref x) (ha : a.access s (B-9) m)
    (hv : (a.value (line ref) m).natAbs ≤ D.limit) :
    Expr D x (value a) (a.value (line ref) m) := by
  cases a with
  | input d i =>
    have u := reg r f fit ha.2.1
    obtain ⟨hB,hs,hw⟩ := r
    have lo := ha.2.2.1
    have hi := ha.2.2.2
    have e : (9+(m i)).toNat = 9+(m i).toNat := by omega
    have act := h (9+(m i).toNat) (by omega) (by omega)
    change (ref (9+(m i).toNat)).natAbs ≤ D.limit at hv
    simp only [Expr,value,Term.Ready,Term.val,u.2,Op.eval,e,act,Instr.value,line]
    exact ⟨⟨⟨by omega,u.1,by omega⟩,⟨by omega,by omega⟩,.inr (by omega),hv⟩,trivial⟩
  | const d z => exact ⟨hv,rfl⟩
  | copy d j => exact reg r f fit ha.2
  | store i j => exact reg r f fit ha.2.1
  | load d j => exact Relocate.answer (a:=.load d j) r f fit ha hv
  | bin d op i j => exact Relocate.answer (a:=.bin d op i j) r f fit ha hv

theorem step (r : Area D B s) (f : Frame B x m) (fit : Fits D.limit m)
    (keep : saved B ref x)
    (ha : a.access s (B-9) m) (hv : (a.value (line ref) m).natAbs ≤ D.limit) :
    Achieves D (translate (.atom a)) x 400 fun y =>
      Frame B y (a.step (line ref) m) ∧ saved B x y := by
  have p : Expr D x (destination a) (B+a.dest m:Nat) := by
    cases a with
    | const d z => exact address r f ha
    | store i j => exact ptr r f fit ha.1 ha.2.2.1 ha.2.2.2
    | _ => exact address r f ha.1
  have v := answer r f fit keep ha hv
  obtain ⟨hB,hs,hw⟩ := r
  have idx := Instr.bound ha
  have st : T.span D (max (destination a).height ((value a).height+1)) := by
    unfold Temp.span
    exact ⟨by cases a <;> simp [T,destination,value,Relocate.value,slot,pointer,addr,Term.height],by change 9 ≤ D.words;omega⟩
  have act := T.store_ok p.1 v.1 st (by rw [p.2];exact ⟨by omega,by omega⟩)
  rw [p.2,v.2,Int.toNat_natCast] at act
  apply (act.le (u:=400) (by cases a <;> simp [destination,value,Relocate.value,slot,pointer,addr,Term.charge])).exec.imp
  intro z h
  refine ⟨⟨(h 0 (.inl (by decide))).trans
    ((set_ne _ _ (by omega : 0 ≠ B+a.dest m)).trans f.base),?_⟩,?_⟩
  · funext j
    apply (h _ (.inr (show 9 ≤ B+j by omega))).trans
    simp [Instr.step,Ram.set,reads f]
  · intro j hj hk
    exact (h _ (.inr hj)).trans (set_ne _ _ (by omega))

end Word3.Probe.Link.Host
