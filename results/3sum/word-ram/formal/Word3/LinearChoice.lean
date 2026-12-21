import Word3.LinearOps
import Word3.LinearSum

set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C : Context X} {L f g : X → ℕ}

theorem NatLinear.ite {P : X → Prop} [DecidablePred P]
    (s : NatLinear C L (fun x => boolNat (P x)))
    (yes : NatLinear C L f) (no : NatLinear C L g) :
    NatLinear C L (fun x => if P x then f x else g x) := by
  obtain ⟨a,ay⟩ := Linear.word yes
  obtain ⟨b,bn⟩ := Linear.word no
  constructor
  · refine ⟨a+b,fun x => ?_⟩
    simp only [Int.natAbs_natCast] at *
    by_cases hp : P x
    · rw [ite_eq_left hp]; exact (ay x).trans (raised (size_two _) (Nat.le_add_right ..))
    · rw [ite_eq_right hp]; exact (bn x).trans (raised (size_two _) (Nat.le_add_left ..))
  intro j hj
  obtain ⟨p⟩ := Linear.program s j hj
  obtain ⟨q⟩ := Linear.program yes j hj
  obtain ⟨r⟩ := Linear.program no j hj
  let top := max p.finish (max q.finish r.finish)
  have hp : p.finish ≤ top := le_max_left _ _
  have hq : q.finish ≤ top := (le_max_left _ _).trans (le_max_right _ _)
  have hr : r.finish ≤ top := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨.seq p.code (.test j r.code q.code),top,p.large.trans_le hp,
    p.clock+(q.clock+r.clock)+1+4+1,p.word+q.word+r.word,?_⟩
  intro x D m h₀
  obtain ⟨y,t,hp',ht,frame,he⟩ := p.run (h₀.weaken hp (by omega))
  have h₁ := h₀.after hp' frame hj hp
  have branch :
      ∃ z c, Run D.input D.length D.words D.limit (if y j = 0 then r.code else q.code) y z c ∧
        c ≤ charge (C.n x) (L x) (q.clock+r.clock) ∧ Keep y z j top ∧ z j = ↑(if P x then f x else g x) := by
    by_cases hx : P x
    · have h₂ := h₁.weaken hq (by omega : q.word ≤ p.word+q.word+r.word)
      obtain ⟨z,c,hc,hcost,hk,hval⟩ := q.run h₂
      rw [ite_eq_right (show y j ≠ 0 by simp [he,boolNat,hx])]
      exact ⟨z,c,hc,charge.up hcost (Nat.le_add_right ..),
        hk.expand le_rfl hq,by rwa [ite_eq_left hx]⟩
    · have h₂ := h₁.weaken hr (by omega : r.word ≤ p.word+q.word+r.word)
      obtain ⟨z,c,hc,hcost,hk,hval⟩ := r.run h₂
      rw [ite_eq_left (show y j = 0 by simp [he,boolNat,hx])]
      exact ⟨z,c,hc,charge.up hcost (Nat.le_add_left ..),
        hk.expand le_rfl hr,by rwa [ite_eq_right hx]⟩
  obtain ⟨z,c,hc,hcost,hk,hval⟩ := branch
  refine ⟨z,_,.seq hp' (.test (h₀.addr (p.large.trans_le hp)) hc),
    ?_,(frame.expand le_rfl hp).trans hk,hval⟩
  have e := charge.extra (charge.plus ht hcost) 4
  rw [show t+(c+3)+1=t+c+4 by omega];exact e

end Word3.Ram
