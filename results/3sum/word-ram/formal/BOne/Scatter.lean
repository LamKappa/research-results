import BOne.VariableSum

/-! An in-place sum. Freshness covers the accumulator and the
permitted scratch interval. An arbitrary installed initial accumulator
is part of the precondition. Logical addition itself costs no extra
sweep when an update touches only one slot. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

def plus {M : X → ℕ} (a f : (x : X) → Fin (M x) → ℤ) (x : X) (i : Fin (M x)) :=
  a x i + f x i

def band (M S : X → ℕ) (x : X) := M x+S x

def Accum (C : Context X) (B S T : X → ℕ) {M : X → ℕ} (f : (x : X) → Fin (M x) → ℤ) :=
  NatFast C B → Fill.Free C B (band M S) →
    ∀ a : (x : X) → Fin (M x) → ℤ, Small C a →
      Does (holding C B a) T (Done C B (band M S) (plus a f))

structure Adds (C : Context X) (S T : X → ℕ) {M : X → ℕ} (f : (x : X) → Fin (M x) → ℤ) : Prop where
  word : Small C f
  run : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ {B : Y → ℕ}, Accum E B (S ∘ π) (T ∘ π) (M:=M ∘ π) (fun y => f (π y))

theorem Adds.pull (h : Adds C S T f) (e : Embeds E C π) :
    Adds E (S ∘ π) (T ∘ π) (M:=M ∘ π) (fun y => f (π y)) :=
  ⟨h.word.pull e,fun i => h.run (e.chain i)⟩

theorem Adds.replace (h : Adds C S T f) (p : ∀ x i, f x i = g x i) : Adds C S T g :=
  (show f=g from funext fun x => funext (p x)) ▸ h

theorem Adds.enlarge (h : Adds C S T f) (w : ∀ x, S x ≤ W x) (l : ∀ x, T x ≤ L x) :
    Adds C W L f := by
  refine ⟨h.word,?_⟩
  intro Y E π e b hb room a sm
  have z (y : Y) : b y+(M (π y)+S (π y)) ≤ b y+(M (π y)+W (π y)) :=
    Nat.add_le_add_left (Nat.add_le_add_left (w _) _) _
  have u : Fill.Free E b (band (M ∘ π) (S ∘ π)) := sub room (fun _ => le_rfl) z
  apply ((h.run e hb u a sm).widen (N:=L ∘ π) (fun _ => l _)).imp
  exact fun _ r => ⟨r.1,fun i hi t => r.2.1 i hi (t.imp_right ((z _).trans)),r.2.2⟩

theorem Adds.pay (h : Adds C S T f) (n : NatFast C M) :
    Paid C (band M S) (fun x => M x+T x) f := by
  refine ⟨fun _ => Nat.le_add_right ..,h.word,?_⟩
  intro Y E π e b hb room
  let z := fun (y : Y) (_ : Fin (M (π y))) => (0:ℤ)
  have q : Small E (N:=M ∘ π) z := ⟨0,fun _ _ => Nat.zero_le _⟩
  have low : Fill.Free E b (M ∘ π) :=
    sub room (fun _ => le_rfl) (fun _ => Nat.add_le_add_left (Nat.le_add_right ..) _)
  have init := Fill.start (f:=z) low hb (e.nat n) fun _ _ _ => Ram.Fast.const _ 0
  refine init.seq (h.run e hb room z q) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro x D m y _ r
    obtain ⟨a,c⟩ := low.place r.1
    exact ⟨r.1,a,c,r.2.2⟩
  · intro x D m y u _ r t
    refine ⟨t.1,?_,fun i => (t.2.2 i).trans (zero_add _)⟩
    exact fun j l k => (t.2.1 j l k).trans (r.2.1 j l (k.imp_right
      (fun v => (Nat.add_le_add_left (Nat.le_add_right ..) _).trans v)))

end BOne.Arrays
