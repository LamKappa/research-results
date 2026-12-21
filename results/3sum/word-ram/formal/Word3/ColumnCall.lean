import Word3.ColumnRead

/-!
Call a relocatable region from the high-level loop compiler. Unlike the
bare relocation stub this wrapper also preserves caller registers 0..8.
The nine saved words lie in ordinary charged compiler scratch.
-/
namespace Word3.Columns
open Word3.Ram

variable {I x y : Store} {r s w src dst l a B t : ℕ} {D : Device} {body : Code}

def moveWords (src dst : ℕ) : ℕ → Code
  | 0 => .skip
  | l+1 => .seq (moveWords src dst l) (.atom (.copy (dst+l) (src+l)))

theorem move_run (hs : src+l ≤ s) (hd : dst+l ≤ s)
    (he : src+l ≤ dst ∨ dst+l ≤ src) (hfit : Fits w x) :
    ∃ u, Run I r s w (moveWords src dst l) x u (17*l+1) ∧
      (∀ i < l, u (dst+i) = x (src+i)) ∧ Keep x u dst (dst+l) := by
  induction l with
  | zero => exact ⟨x,.skip,fun _ h => False.elim (by omega),Keep.refl x dst (dst+0)⟩
  | succ l ih =>
    obtain ⟨y,run,hv,hf⟩ := ih (by omega) (by omega) (by omega)
    have copy : Run I r s w (.atom (.copy (dst+l) (src+l))) y
        (Ram.set y (dst+l) (x (src+l))) 16 :=
      Kron.run_copy (by omega) (by omega) (hf _ (by omega)) (hfit _)
    rw [show 17*(l+1)+1=17*l+1+16+1 by omega]
    have hrun := Run.seq run copy
    refine ⟨_,hrun,?_,(hf.expand (r:=dst+(l+1)) le_rfl (by omega)).trans
      (Keep.store (i:=dst+l) y (x (src+l)) (by omega) (by omega))⟩
    intro i hi
    by_cases e : i=l
    · subst i;exact set_same ..
    exact (set_ne _ _ (by omega)).trans (hv i (by omega))

def call (a : ℕ) (body : Code) :=
  Code.seq (moveWords 0 (a+1) 9)
    (.seq (.atom (.copy 0 a))
      (.seq (Relocate.program body) (moveWords (a+1) 0 9)))

theorem call_run (h : Relocate.Area D B s) (ha : 9 ≤ a) (hb : a+10 ≤ B)
    (hx : x a = (B : ℤ)) (hfit : Fits D.limit x)
    (hr : Run D.input D.length s D.limit body (Relocate.view B x) y t) :
    Achieves D (call a body) x (32*t+327) fun z =>
      Relocate.view B z = y ∧
      (∀ i < B, i ≤ a ∨ a+10 ≤ i → z i = x i) ∧ Fits D.limit z := by
  have hs := h.space
  obtain ⟨u,ru,h₁,h₂⟩ := move_run (src:=0) (dst:=a+1) (l:=9) (I:=D.input) (r:=D.length)
    (s:=D.words) (by omega) (by omega) (by omega) hfit
  let v := Ram.set u 0 (B : ℤ)
  have rv : Run D.input D.length D.words D.limit (.atom (.copy 0 a)) u v 16 :=
    Kron.run_copy (by omega) (by omega) ((h₂ _ (by omega)).trans hx)
      (by rw [Int.natAbs_natCast];exact (Nat.le_add_right B s).trans (hs.trans h.short))
  have hv : Relocate.view B v = Relocate.view B x := by
    funext i
    exact (set_ne _ _ (by omega : B+i ≠ 0)).trans (h₂ _ (by omega))
  rw [←hv] at hr
  obtain ⟨z,l,rz,hl,_,hz,hg,hfit'⟩ :=
    Relocate.call (x:=v) h (set_same ..) (rv.safe (ru.safe hfit)) hr
  obtain ⟨q,rq,ht,hu⟩ := move_run (src:=a+1) (dst:=0) (l:=9) (I:=D.input) (r:=D.length)
    (s:=D.words) (by omega) (by omega) (by omega) hfit'
  have run := Run.seq ru (Run.seq rv (Run.seq rz rq))
  refine ⟨q,_,run,by omega,?_,?_,run.safe hfit⟩
  · funext i
    exact (hu (B+i) (by omega)).trans (congrFun hz i)
  · intro i hi he
    by_cases hj : i < 9
    · have hi' := (ht i hj).trans ((hg _ (by omega) (by omega)).trans
        ((set_ne _ _ (by omega : a+1+i ≠ 0)).trans (h₁ i hj)))
      simpa only [Nat.zero_add] using hi'
    exact (hu _ (by omega)).trans ((hg _ (by omega) (.inl hi)).trans
      ((set_ne _ _ (by omega : i ≠ 0)).trans (h₂ _ (by omega))))

end Word3.Columns
