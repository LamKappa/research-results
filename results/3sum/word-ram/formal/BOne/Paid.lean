import BOne.ReadCost

/-! A produced array and its uniform short-word bound. We carry
both pieces of information together when nesting programs. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace BOne.Arrays
open Word3 Word3.Ram Word3.Ram.Counter
variable {X Y : Type} {C : Context X} {E : Context Y}
    {π : Y → X} {N M L S T W : X → ℕ}
    {f g : (x : X) → Fin (M x) → ℤ}

structure Paid (C : Context X) (S T : X → ℕ) {M : X → ℕ}
    (f : (x : X) → Fin (M x) → ℤ) : Prop where
  large : ∀ x, M x ≤ S x
  word : Small C f
  code : Can C S T f

theorem Paid.pull (h : Paid C S T f) (e : Embeds E C π) :
    Paid E (S ∘ π) (T ∘ π) (M:=M ∘ π) (fun y => f (π y)) :=
  ⟨fun _ => h.large _,h.word.pull e,h.code.pull e⟩

theorem Paid.enlarge (h : Paid C S T f) (w : ∀ x, S x ≤ W x) (l : ∀ x, T x ≤ L x) :
    Paid C W L f :=
  ⟨fun x => (h.large x).trans (w x),h.word,h.code.enlarge w l⟩

theorem Paid.factor (h : Paid C S T f) (k : ℕ) (u : ∀ x, T x ≤ k*L x) :
    Paid C S L f := ⟨h.large,h.word,h.code.factor k u⟩

theorem Paid.replace (h : Paid C S T f) (he : ∀ x j, f x j = g x j) :
    Paid C S T g :=
  (show f=g from funext fun x => funext (he x)) ▸ h

theorem paid (hm : NatFast C M) (h : Fill.Local C M f) : Paid C M M f :=
  ⟨fun _ => le_rfl,Resolve.local_word h hm,pointwise hm h⟩

theorem Eval.paid (h : Eval C M T f) (m : NatFast C M) :
    Paid C M (fun x => M x*(T x+1)) f :=
  ⟨fun _ => le_rfl,h.small m,h.run m⟩

variable {u : (x : X) → Fin (N x) → Fin (M x) → ℤ}

def Each (C : Context X) (S T : X → ℕ) {N M : X → ℕ}
    (u : (x : X) → Fin (N x) → Fin (M x) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      Paid E (S ∘ π) (T ∘ π) (M:=M ∘ π) (fun y => u (π y) (j y))

theorem Each.word (h : Each C S T u) (n : NatFast C N) : Modest C u := by
  let V := fun (_ : X) (_ : ℕ) => (0:ℤ)
  obtain ⟨k,hk⟩ := (h (down C N V C.first le_rfl) Sigma.snd
    (index n.word V C.first le_rfl)).word
  exact ⟨k,fun x i j => hk ⟨x,i⟩ j⟩

theorem Each.code (h : Each C S T u) : Rows C S T u :=
  fun ⦃_ _ _⦄ e i t => (h e i t).code

theorem Each.sum (h : Each C S T u) (n : NatFast C N) (m : NatFast C M) (s : ∀ x, M x ≤ S x) :
    Paid C (sumSpace M S) (sumCost N M T) (total u) :=
  ⟨fun _ => Nat.le_add_right ..,(h.word n).sum n,accumulate n m s (h.word n) h.code⟩

theorem Each.tile (h : Each C S T u) (n : NatFast C N) (m : NatFast C M) :
    Paid C (Sweep.amount N M S) (fun x => N x*(T x+1)) (flatten u) :=
  ⟨fun _ => Nat.le_add_right ..,(h.word n).flat,Arrays.tile n m h.code⟩

end BOne.Arrays
