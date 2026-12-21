import Word3.Action
import Word3.Output
import Word3.KronMachine
import Word3.Subroutine

/-! A final destructive copy to address zero. The two control words are
    computed by the scalar compiler. The six extra source slots carry
    arbitrary fitting values and are outside the answer contract. -/
set_option autoImplicit false
namespace Word3.Resolve
open Ram

variable {X : Type} {C : Context X} {B L : X → ℕ} {D : Device} {m : Store}
    {src len a : ℕ}

def send (a : ℕ) :=
  Code.seq (.atom (.copy 0 a)) (.seq (.atom (.copy 1 (a+1))) Copy.output)

theorem send_run (ha : 2 ≤ a) (hu : a+1 < D.words)
    (h₀ : m a = (len:ℤ)) (h₁ : m (a+1) = (src:ℤ))
    (lo : len+6 ≤ src) (bound : src+(len+6) ≤ D.words)
    (wide : D.words ≤ D.limit) (fit : Fits D.limit m) :
    Achieves D (send a) m (294+288*len) (fun y => ∀ i < len, y i = m (src+i)) := by
  let u := Ram.set m 0 (m a)
  let v := Ram.set u 1 (m (a+1))
  have r₁ : Run D.input D.length D.words D.limit (.atom (.copy 0 a)) m u 16 :=
    Kron.run_copy (by omega) (by omega) rfl (fit _)
  have r₂ : Run D.input D.length D.words D.limit (.atom (.copy 1 (a+1))) u v 16 :=
    Kron.run_copy (by omega) (by omega) (set_ne _ _ (by omega)) (fit _)
  have room : Copy.Room D src len (Relocate.view src m) :=
    ⟨lo,bound,wide,fun _ _ => fit _⟩
  obtain ⟨y,t,h,ht,hg⟩ := Copy.finish (m:=v) room
    ((set_ne _ _ (by decide : 0 ≠ 1)).trans ((set_same ..).trans h₀))
    ((set_same ..).trans h₁) (fun i _ =>
      (set_ne _ _ (by omega : src+i ≠ 1)).trans (set_ne _ _ (by omega)))
  exact ⟨y,_,r₁.seq (r₂.seq h),by omega,hg⟩

theorem send_all (hl : NatFast C L) (hb : NatFast C B) (ha : 2 ≤ C.first)
    (room : ∀ {x D r}, C.ready x D r →
      C.fence x ≤ B x ∧ L x+6 ≤ B x ∧ B x+(L x+6) ≤ D.words) :
    Does C L (fun x _ m y => ∀ i < L x, y i = m (B x+i)) := by
  obtain ⟨p⟩ := Fast.program hl C.first le_rfl
  obtain ⟨q⟩ := Fast.program hb (C.first+1) (Nat.le_succ _)
  let top := p.finish + q.finish
  have hp : p.finish ≤ top := Nat.le_add_right ..
  have hq : q.finish ≤ top := Nat.le_add_left ..
  refine ⟨.seq p.code (.seq q.code (send C.first)),top,p.word+q.word,
    (p.clock+q.clock+1)+294+1+2+1,?_⟩
  intro x D m r
  obtain ⟨u,t,r₁,ht,hk,hu⟩ := p.run (r.weaken hp (by omega))
  obtain ⟨v,l,r₂,hl',hg,hv⟩ := q.run ((r.after r₁ hk le_rfl hp).weaken hq (by omega))
  obtain ⟨lo,hi,hbound⟩ := room r.data
  have hf : v C.first = (L x:ℤ) :=
    (hg _ (.inl (Nat.lt_succ_self _))).trans hu
  obtain ⟨y,b,r₃,hb',he⟩ := send_run (D:=D) (m:=v) ha (r.addr (q.large.trans_le hq))
    hf hv hi hbound r.short (r₂.safe (r₁.safe r.valid))
  have htot : t+l ≤ charge (C.n x) (L x) (p.clock+q.clock+1) :=
    charge.plus (ht.trans (charge.ge ..)) (hl'.trans (charge.ge ..))
  have hsend : b ≤ charge (C.n x) (L x) 294 := by
    apply hb'.trans
    apply le_trans _ (Nat.mul_le_mul_left (L x+1) (fixed (bits_two (C.n x)) 294))
    omega
  refine ⟨y,_,r₁.seq (r₂.seq r₃),?_,?_⟩
  · rw [show t+(l+b+1)+1=t+l+b+2 by omega]
    exact charge.extra (charge.plus htot hsend) 2
  intro i hi
  have hk' := r.room
  exact (he _ hi).trans ((hg _ (.inr (by omega))).trans (hk _ (.inr (by omega))))

end Word3.Resolve
