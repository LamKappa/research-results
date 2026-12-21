import Word3.ColumnCall
import Word3.Action

/-!
A reusable rule for a charged local RAM program whose base address is
computed at run time. The caller's protected prefix survives even when
it contains operands and counters in registers 0..8.
-/
set_option autoImplicit false
namespace Word3.Columns
open Word3.Ram

variable {X : Type} {C : Context X} {L B : X → ℕ}
    {body : Code} {clock width : ℕ} {P : X → Store → Store → Prop}

def Returned (C : Context X) (B : X → ℕ) (P : X → Store → Store → Prop) : Goal X :=
  fun x _ m y => P x (Relocate.view (B x) m) (Relocate.view (B x) y) ∧
    ∀ i < B x, i < C.first ∨ C.fence x ≤ i → y i = m i

theorem invoke (hb : NatFast C B)
    (space : ∀ {x D m}, C.ready x D m → C.fence x ≤ B x ∧ B x ≤ D.words)
    (run : ∀ {x D m}, C.ready x D m → (C.n x+2)^width ≤ D.limit →
      D.words ≤ D.limit → Fits D.limit m →
      ∃ y t, Run D.input D.length (D.words-B x) D.limit body (Relocate.view (B x) m) y t ∧
        t ≤ charge (C.n x) (L x) clock ∧ P x (Relocate.view (B x) m) y) :
    Does C L (Returned C B P) := by
  let a := C.first+9
  obtain ⟨p⟩ := Fast.program hb a (Nat.le_add_right ..)
  let top := p.finish+(a+10)
  have h₁ : p.finish ≤ top := Nat.le_add_right ..
  have h₂ : a+10 ≤ top := Nat.le_add_left ..
  refine ⟨.seq p.code (call a body),top,p.word+width,p.clock+(clock+32+327+1)+1+1+1,?_⟩
  intro x D m r
  obtain ⟨hx,hd⟩ := space r.data
  have hw := r.room.trans hx
  have ha : 9 ≤ a := Nat.le_add_left ..
  have hB : a+10 ≤ B x := h₂.trans hw
  have hr : Relocate.Area D (B x) (D.words-B x) :=
    ⟨by omega,by omega,r.short⟩
  obtain ⟨u,t,ru,ht,hkeep,hval⟩ := p.run (r.weaken h₁ (Nat.le_add_right ..))
  obtain ⟨y,v,ry,hv,hP⟩ := run r.data (r.width (Nat.le_add_left ..)) r.short r.valid
  have he : Relocate.view (B x) u = Relocate.view (B x) m := by
    funext i
    exact hkeep _ (.inr (by omega))
  rw [←he] at ry
  obtain ⟨z,k,rz,hk,hz,hf,_⟩ := call_run hr ha hB hval (ru.safe r.valid) ry
  have hmul : 32*v ≤ charge (C.n x) (L x) (clock+32) := by
    rw [Nat.mul_comm]
    apply (Nat.mul_le_mul hv (fixed (bits_two (C.n x)) 32)).trans_eq
    rw [charge,charge,Nat.mul_assoc,←Nat.pow_add]
  have hclock := hk.trans (charge.extra hmul 327)
  have ht' : t ≤ charge (C.n x) (L x) p.clock := ht.trans (charge.ge ..)
  refine ⟨z,_,Run.seq ru rz,charge.extra (charge.plus ht' hclock) 1,⟨by rwa [hz],?_⟩⟩
  intro i hi h
  have ha' : C.first ≤ a := Nat.le_add_right ..
  have hr' : top ≤ C.fence x := r.room
  exact (hf i hi (by omega)).trans (hkeep _ (by omega))

end Word3.Columns
