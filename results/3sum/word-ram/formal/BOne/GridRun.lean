import BOne.VectorSites
import BOne.Shrink

/-! A grid can be used in later passes only after explicit payment
of its construction and provision of a disjoint writable span. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y A : Type} {r : ℕ} {C : Context X} {E : Context Y}
    {π : Y → X} {d S T W L M : X → ℕ} {v : (x : X) → (Fin (d x) → A) → ℤ}
    {e : A ≃ Fin r}

structure Made (C : Context X) (e : A ≃ Fin r) (d S T : X → ℕ)
    (v : (x : X) → (Fin (d x) → A) → ℤ) : Prop where
  large : ∀ x, r^d x ≤ S x
  word : Light C (d:=d) v
  code : Can C S T (N:=fun x => r^d x) (grid e v)

theorem Made.consume (h : Made C e d S T v) (hr : 0 < r) (w : Width C d)
    {g : (x : X) → Fin (M x) → ℤ} (hw : NatFast C W)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Access E (d ∘ π) (fun y => v (π y)) →
      Can E (W ∘ π) (L ∘ π) (N:=M ∘ π) (fun y => g (π y))) :
    Can C (fun x => W x+S x) (fun x => T x+L x) g := by
  refine join (f:=grid e v) (W:=W) (L:=L) (S:=S) (T:=T) (U:=M)
    h.code (h.word.grid e) h.large hw ?_
  intro Y E π u get
  exact next u (access (v:=fun y => v (π y)) e hr (w.pull u) get)

theorem Light.pull (h : Light C v) (b : Embeds E C π) :
    Light E (d:=d ∘ π) (fun y => v (π y)) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,fun y i => by rw [b.n];exact hj _ _⟩

theorem Made.pull (h : Made C e d S T v) (b : Embeds E C π) :
    Made E e (d ∘ π) (S ∘ π) (T ∘ π) (fun y => v (π y)) :=
  ⟨fun _ => h.large _,h.word.pull b,h.code.pull b⟩

theorem Made.enlarge (h : Made C e d S T v)
    (w : ∀ x, S x ≤ W x) (l : ∀ x, T x ≤ L x) :
    Made C e d W L v :=
  ⟨fun x => (h.large x).trans (w x),h.word,h.code.enlarge w l⟩

theorem Light.mul (a : Light C v)
    {u : (x : X) → (Fin (d x) → A) → ℤ} (b : Light C u) :
    Light C (d:=d) (fun x i => v x i * u x i) := by
  obtain ⟨j,hj⟩ := a
  obtain ⟨k,hk⟩ := b
  refine ⟨j+k,fun x i => ?_⟩
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul (hj x i) (hk x i)

theorem Access.mul (a : Access C d v)
    {u : (x : X) → (Fin (d x) → A) → ℤ} (b : Access C d u) :
    Access C d (fun x i => v x i * u x i) :=
  fun ⦃_ _ _⦄ e i h => (a e i h).mul (b e i h)

end BOne.Arrays
