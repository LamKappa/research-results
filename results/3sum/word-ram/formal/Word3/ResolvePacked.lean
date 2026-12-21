import Word3.ResolveTotals

/-! Compile a simultaneous four-field answer row. Time for each fixed
    field is paid explicitly, so no accumulator field is a free oracle. -/
set_option autoImplicit false
namespace Word3.Resolve
open Word3.Ram

def takeRef (side : Bool) (v : Ref) : ℤ := if side then v.2 else v.1

def ref (r : Summary) (side : Bool) := pick (takeRef side) r.hit

structure Quick {X : Type} (C : Context X) (f : X → Summary) : Prop where
  count : Fast C (fun x => (f x).total.1)
  weight : Fast C (fun x => (f x).total.2)
  test : Fast C (fun x => ((f x).hit.isSome.toNat : ℤ))
  field : ∀ k, Fast C (fun x => ref (f x) k)

structure Scan {X : Type} (C : Context X) (L : X → ℕ) (f : X → Summary) : Prop where
  count : Linear C L (fun x => (f x).total.1)
  weight : Linear C L (fun x => (f x).total.2)
  field : ∀ k, Linear C L (fun x => ref (f x) k)

def Local {X : Type} (C : Context X) (N : X → ℕ)
    (f : (x : X) → Fin (N x) → Summary) :=
  ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ i : (y : Y) → Fin (N (π y)), NatFast E (fun y => (i y).val) →
      Quick E (fun y => f (π y) (i y))

variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {L M N : X → ℕ} {f g : X → Summary} {t : (x : X) → Fin (N x) → Summary}

theorem Quick.blank (C : Context X) : Quick C (fun _ => Resolve.blank) :=
  ⟨Fast.const C 0,Fast.const C 0,Fast.const C 0,fun _ => Fast.const C 0⟩

theorem Quick.under {P : X → Prop} [DecidablePred P] (h : Tests C P)
    (yes : Quick (C.under P) (fun x => f x.val))
    (no : Quick (C.under fun x => ¬P x) (fun x => f x.val)) :
    Quick C f :=
  ⟨Fast.cases h yes.count no.count,Fast.cases h yes.weight no.weight,Fast.cases h yes.test no.test,
    fun k => Fast.cases h (yes.field k) (no.field k)⟩

theorem Quick.change (h : Quick C f) (he : ∀ x, f x = g x) : Quick C g :=
  (funext he : f=g) ▸ h

theorem Scan.widen (h : Scan C L f) (he : ∀ x, L x ≤ M x) : Scan C M f :=
  ⟨Resolve.widen h.count he,Resolve.widen h.weight he,fun k => Resolve.widen (h.field k) he⟩

theorem Scan.change (h : Scan C L f) (he : ∀ x, f x = g x) : Scan C L g :=
  (funext he : f=g) ▸ h

theorem Scan.join (hs : Scan C L f) (ht : Scan C L g)
    (h : ∀ x, (f x).hit.isSome = true ↔ 0 < (f x).total.1) :
    Scan C L (fun x => (f x).join (g x)) := by
  have flag := ((Fast.const C 0).linear L).lt hs.count
  refine ⟨hs.count.add ht.count,hs.weight.add ht.weight,?_⟩
  intro k
  apply (select (P:=fun x => 0 < (f x).total.1) flag (hs.field k) (ht.field k)).change
  intro x
  simp only [←h x,Summary.join,ref]
  cases e : (f x).hit <;> simp

theorem Scan.merge (hn : NatFast C N) (ht : Local C N t) :
    Scan C N (fun x => Summary.merge (t x)) := by
  constructor
  · apply (signed_sum (f:=fun x i => (t x i).total.1) hn
      (fun e i h => (ht e i h).count)).change
    intro x
    simp [Summary.merge,Prod.fst_sum]
  · apply (signed_sum (f:=fun x i => (t x i).total.2) hn
      (fun e i h => (ht e i h).weight)).change
    intro x
    simp [Summary.merge,Prod.snd_sum]
  intro k
  exact search (A:=fun _ => Ref) (probe:=fun x i => (t x i).hit) (get:=fun _ => takeRef k)
    hn (fun e i h => (ht e i h).test) (fun e i h => (ht e i h).field k)

theorem Scan.read (h : Scan C L f) {i : X → ℕ} (hi : NatFast C i) :
    Linear C L (fun x => AnswerVector.fields (f x).row (i x)) := by
  have h₀ := hi.eq (NatFast.const C 0)
  have h₁ := hi.eq (NatFast.const C 1)
  have h₂ := hi.eq (NatFast.const C 2)
  have href := select (P:=fun x => i x=2) (h₂.linear L) (h.field false) (h.field true)
  have hw := select (P:=fun x => i x=1) (h₁.linear L) h.weight href
  exact select (P:=fun x => i x=0) (h₀.linear L) h.count hw

end Word3.Resolve
