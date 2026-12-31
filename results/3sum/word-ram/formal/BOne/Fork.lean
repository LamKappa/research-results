import BOne.PaidUse

/-! A paid data-dependent branch on a word test. The test is
executed exactly once. Both alternatives must respect the incoming
frame and carry the full cost of their own branches. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y}
    {π : Y → X} {N M S T W L : X → ℕ}
    {P : X → Prop} [DecidablePred P] {f : (x : X) → Fin (M x) → ℤ}

theorem branch (test : Tests C P) {R : Goal X}
    (stable : ∀ {x D m u v}, Keep m u C.first (C.fence x) → R x D u v → R x D m v)
    (yes : Does (C.under P) (fun y => T y.val) (fun y => R y.val))
    (no : Does (C.under fun x => ¬P x) (fun y => T y.val) (fun y => R y.val)) :
    Does C T R := by
  obtain ⟨p⟩ := Ram.Fast.program test C.first le_rfl
  obtain ⟨c,s,w,r,h⟩ := yes
  obtain ⟨b,g,z,t,l⟩ := no
  refine ⟨.seq p.code (.test C.first b c),p.finish+s+g,p.word+w+z,
    p.clock+(r+t)+1+4+1,?_⟩
  intro x D m h₀
  have hp : p.finish ≤ p.finish+s+g := by omega
  obtain ⟨u,a,hr,ht,k,v⟩ := p.run (h₀.weaken hp (by omega))
  have hu := h₀.after hr k le_rfl hp
  have he := k.expand le_rfl (hp.trans h₀.room)
  have go : Achieves D (if u C.first = 0 then b else c) u (charge (C.n x) (T x) (r+t))
      (R x D m) := by
    by_cases e : P x
    · rw [ite_eq_right (show u C.first ≠ 0 by simp [v,boolNat,e])]
      have j := h ((hu.under e).weaken (by omega) (by omega))
      exact (j.imp fun _ x => stable he x).le (charge.up le_rfl (Nat.le_add_right ..))
    · rw [ite_eq_left (show u C.first = 0 by simp [v,boolNat,e])]
      have j := l ((hu.under e).weaken (by omega) (by omega))
      exact (j.imp fun _ x => stable he x).le (charge.up le_rfl (Nat.le_add_left ..))
  obtain ⟨y,j,hj,hc,e⟩ := go
  refine ⟨y,_,.seq hr (.test (h₀.addr (p.large.trans_le hp)) hj),?_,e⟩
  rw [show a+(j+3)+1=a+j+4 by omega]
  exact charge.extra (charge.plus (ht.trans (charge.ge ..)) hc) 4

theorem restrict (e : Embeds E C π) (P : X → Prop) :
    Embeds (E.under fun y => P (π y)) (C.under P) (fun y => ⟨π y.val,y.property⟩) :=
  ⟨fun _ => e.n _,e.first,fun _ => e.fence _,fun h => e.ready h⟩

theorem restrict_free {B : X → ℕ} (P : X → Prop) (g : Fill.Free C B S) :
    Fill.Free (C.under P) (fun x => B x.val) (fun x => S x.val) :=
  ⟨fun h => g.place h, fun h k => g.keep h k⟩

theorem Can.cases (test : Tests C P)
    (yes : Can (C.under P) (S ∘ Subtype.val) (T ∘ Subtype.val)
      (N:=M ∘ Subtype.val) (fun y => f y.val))
    (no : Can (C.under fun x => ¬P x) (S ∘ Subtype.val) (T ∘ Subtype.val)
      (N:=M ∘ Subtype.val) (fun y => f y.val)) :
    Can C S T f := by
  intro Y E π e b hb g
  have t : Tests E (fun y => P (π y)) := e.nat test
  refine branch t ?_ ?_ ?_
  · intro x D m u v k r
    exact ⟨r.1,fun j l a => (r.2.1 j l a).trans (k j l),r.2.2⟩
  · exact yes (restrict e P) ((E.enter _).nat hb) (restrict_free _ g)
  · exact no (restrict e (fun x => ¬P x)) ((E.enter _).nat hb) (restrict_free _ g)

theorem Paid.cases (test : Tests C P)
    (yes : Paid (C.under P) (S ∘ Subtype.val) (T ∘ Subtype.val)
      (M:=M ∘ Subtype.val) (fun y => f y.val))
    (no : Paid (C.under fun x => ¬P x) (S ∘ Subtype.val) (T ∘ Subtype.val)
      (M:=M ∘ Subtype.val) (fun y => f y.val)) :
    Paid C S T f := by
  refine ⟨?_,?_,Can.cases test yes.code no.code⟩
  · intro x
    by_cases e : P x
    · exact yes.large ⟨x,e⟩
    · exact no.large ⟨x,e⟩
  · obtain ⟨u,hu⟩ := yes.word
    obtain ⟨v,hv⟩ := no.word
    refine ⟨u+v,fun x i => ?_⟩
    by_cases e : P x
    · exact (hu ⟨x,e⟩ i).trans (raised (size_two _) (Nat.le_add_right ..))
    · exact (hv ⟨x,e⟩ i).trans (raised (size_two _) (Nat.le_add_left ..))

end BOne.Arrays
