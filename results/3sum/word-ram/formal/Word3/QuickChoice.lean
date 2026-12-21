import Word3.QuickRead

set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C : Context X} {f g h : X → ℤ} {u v : X → ℕ}

def Tests (C : Context X) (P : X → Prop) [DecidablePred P] :=
  NatFast C (fun x => boolNat (P x))

theorem Init.under {x : X} {P : X → Prop} {D m a w} (h : Init C x D m a w) (hx : P x) :
    Init (C.under P) ⟨x,hx⟩ D m a w :=
  ⟨h.data,h.room,h.cells,h.short,h.bound,h.valid⟩

theorem Fast.cases {P : X → Prop} [DecidablePred P] (s : Tests C P)
    (yes : Fast (C.under P) (fun x => f x.val))
    (no : Fast (C.under fun x => ¬P x) (fun x => f x.val)) : Fast C f := by
  obtain ⟨a,ay⟩ := yes.word
  obtain ⟨b,bn⟩ := no.word
  constructor
  · refine ⟨a+b,fun x => ?_⟩
    by_cases hp : P x
    · exact (ay ⟨x,hp⟩).trans (raised (size_two _) (Nat.le_add_right ..))
    · exact (bn ⟨x,hp⟩).trans (raised (size_two _) (Nat.le_add_left ..))
  intro j hj
  obtain ⟨p⟩ := Fast.program s j hj
  obtain ⟨q⟩ := yes.program j hj
  obtain ⟨r⟩ := no.program j hj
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
        c ≤ bits (C.n x) ^ (q.clock+r.clock) ∧ Keep y z j top ∧ z j = f x := by
    by_cases hx : P x
    · have h₂ := h₁.weaken hq (by omega : q.word ≤ p.word+q.word+r.word)
      obtain ⟨z,c,hc,hcost,hk,hval⟩ := q.run (h₂.under hx)
      rw [ite_eq_right (show y j ≠ 0 by simp [he,boolNat,hx])]
      exact ⟨z,c,hc,hcost.trans (raised (bits_two _) (Nat.le_add_right ..)),
        hk.expand le_rfl hq,hval⟩
    · have h₂ := h₁.weaken hr (by omega : r.word ≤ p.word+q.word+r.word)
      obtain ⟨z,c,hc,hcost,hk,hval⟩ := r.run (h₂.under hx)
      rw [ite_eq_left (show y j = 0 by simp [he,boolNat,hx])]
      exact ⟨z,c,hc,hcost.trans (raised (bits_two _) (Nat.le_add_left ..)),
        hk.expand le_rfl hr,hval⟩
  obtain ⟨z,c,hc,hcost,hk,hval⟩ := branch
  refine ⟨z,_,.seq hp' (.test (h₀.addr (p.large.trans_le hp)) hc),
    ?_,(frame.expand le_rfl hp).trans hk,hval⟩
  have e := plus_bound (bits_two _) (plus_bound (bits_two _) ht hcost) (fixed (bits_two (C.n x)) 4)
  rw [show t+(c+3)+1=t+c+4 by omega];exact e

theorem NatFast.cases {P : X → Prop} [DecidablePred P] (s : Tests C P)
    (yes : NatFast (C.under P) (fun x => u x.val))
    (no : NatFast (C.under fun x => ¬P x) (fun x => u x.val)) : NatFast C u :=
  Fast.cases s yes no

theorem Fast.ite {P : X → Prop} [DecidablePred P] (s : Tests C P)
    (yes : Fast C f) (no : Fast C g) : Fast C (fun x => if P x then f x else g x) :=
  Fast.cases s
    (((C.enter _).value yes).change (fun y => (ite_eq_left y.2).symm))
    (((C.enter _).value no).change (fun y => (ite_eq_right y.2).symm))

theorem NatFast.ite {P : X → Prop} [DecidablePred P] (s : Tests C P)
    (yes : NatFast C u) (no : NatFast C v) : NatFast C (fun x => if P x then u x else v x) :=
  (Fast.ite s yes no).change (fun x => by by_cases h : P x <;> simp [h])

theorem NatFast.sub (a : NatFast C u) (b : NatFast C v) :
    NatFast C (fun x => u x - v x) := by
  apply NatFast.cases (P := fun x => u x < v x) (a.lt b)
  · exact (NatFast.const _ 0).change fun x => (Nat.sub_eq_zero_of_le x.2.le).symm
  · exact ((C.enter _).nat a).sub_le ((C.enter _).nat b) fun x => Nat.le_of_not_gt x.2

theorem NatFast.min (a : NatFast C u) (b : NatFast C v) :
    NatFast C (fun x => Min.min (u x) (v x)) :=
  (NatFast.ite (P := fun x => u x < v x) (a.lt b) a b).change fun x => by split <;> omega

theorem NatFast.max (a : NatFast C u) (b : NatFast C v) :
    NatFast C (fun x => Max.max (u x) (v x)) :=
  (NatFast.ite (P := fun x => u x < v x) (a.lt b) b a).change fun x => by split <;> omega

end Word3.Ram
