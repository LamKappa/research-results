import BOne.Raised

/-! Repeat a transformation with read-only access to the previous
vector. During every pass the loop remembers the incoming store so
that no work bands from earlier iterations remain live. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace BOne.Arrays.Iter
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N M S B : X → ℕ}

def area (M S : X → ℕ) (x : X) := M x + S x
def first (N : X → ℕ) {M : X → ℕ} (f : (x : X) → ℕ → Fin (M x) → ℤ) (x : X) := f x (N x)
def last {M : X → ℕ} (f : (x : X) → ℕ → Fin (M x) → ℤ) (x : X) := f x 0
def proj (N : X → ℕ) (j : Tour.Index N) := j.1.1
def work (B M : X → ℕ) {N : X → ℕ} (j : Tour.Index N) := B j.1.1 + M j.1.1
def value (N : X → ℕ) {M : X → ℕ} (f : (x : X) → ℕ → Fin (M x) → ℤ)
    (j : Tour.Index N) : Fin ((M ∘ proj N) j) → ℤ := f j.1.1 j.1.2.val
def old (N : X → ℕ) {M : X → ℕ} (f : (x : X) → ℕ → Fin (M x) → ℤ)
    (j : Tour.Index N) : Fin ((M ∘ proj N) j) → ℤ := f j.1.1 (j.1.2.val+1)

structure State (C : Context X) (B S : X → ℕ) {M : X → ℕ}
    (f : (x : X) → ℕ → Fin (M x) → ℤ) (x : X) (D : Device)
    (m : Store) (i : ℕ) (u : Store) : Prop where
  data : C.ready x D u
  frame : Fill.Frame C B (area M S) x m u
  table : Fill.Installed u (B x) (f x i)

variable (N) (g : Fill.Free C B (area M S)) (f : (x : X) → ℕ → Fin (M x) → ℤ)

def turn (N : X → ℕ) (g : Fill.Free C B (area M S)) (f : (x : X) → ℕ → Fin (M x) → ℤ) :
    Tour (holding C B (first N f)) N where
  state := State C B S f
  change := by
    intro x D m i y z h e
    have a := (g.place h.data).1
    change Keep y z C.first (C.fence x) at e
    exact ⟨C.stable h.data e,fun j l r => (e _ l).trans (h.frame j l r),
      fun j => (e _ (.inr (by omega))).trans (h.table j)⟩
  start := by
    rintro x D m y ⟨h,a,_,t⟩ e
    change Keep m y C.first (C.fence x) at e
    exact ⟨C.stable h e,fun j l _ => e j l,fun j => (e _ (.inr (by omega))).trans (t j)⟩

def bare (C : Context X) (N : X → ℕ) : Context (Tour.Index N) where
  n j := C.n j.1.1
  first := C.first+2
  fence j := C.fence j.1.1
  ready j D u := C.ready j.1.1 D u
  stable := fun h e => C.stable h (e.expand (Nat.le_add_right ..) le_rfl)

theorem forget_bare : Embeds (bare C N) C (proj N) :=
  ⟨fun _ => rfl,Nat.le_add_right ..,fun _ => rfl,fun r => r⟩

theorem inside : Embeds (turn N g f).stage C (proj N) :=
  ⟨fun _ => rfl,Nat.le_add_right ..,fun _ => rfl,fun r => r.1.data⟩

theorem see (b : NatFast C B)
    (h : Small (turn N g f).stage (old N f)) :
    Fill.Local (turn N g f).stage (M ∘ proj N) (old N f) := by
  intro Y E π e i hi
  have t := (inside N g f).chain e
  apply Ram.Fast.load ((t.nat b).add hi)
  · intro y D m r
    have u := (e.ready r).1
    have a := (g.place u.data).2
    have l := Nat.add_lt_add_left (i y).isLt (B (proj N (π y)))
    refine ⟨l.trans_le ((Nat.add_le_add_left (Nat.le_add_right _ (S _)) _).trans a),?_⟩
    exact u.table _
  · obtain ⟨w,hw⟩ := h.pull e
    exact ⟨w,fun _ => hw _ _⟩

theorem workspace (room : ∀ {x D m}, C.ready x D m → C.first+2 ≤ C.fence x) :
    Fill.Free (turn N g f).stage (work B M) (S ∘ proj N) := by
  constructor
  · intro j D m h
    obtain ⟨a,b⟩ := g.place h.1.data
    exact ⟨a.trans (Nat.le_add_right ..),(Nat.add_assoc ..).le.trans b⟩
  intro j D m u h e
  have r : State C B S f j.1.1 D j.2 (j.1.2.val+1) m := h.1
  have l := (room r.data).trans (g.place r.data).1
  change Keep m u (B j.1.1+M j.1.1) (B j.1.1+M j.1.1+S j.1.1) at e
  have p : Keep m u (B j.1.1) (B j.1.1+area M S j.1.1) :=
    e.expand (Nat.le_add_right ..) (Nat.add_assoc ..).le
  refine ⟨⟨g.keep r.data p,fun i a b => (p i b).trans (r.frame i a b),?_⟩,
    (e _ (.inl (show C.first < B j.1.1+M j.1.1 by omega))).trans h.2.1,
    (e _ (.inl (show C.first+1 < B j.1.1+M j.1.1 by omega))).trans h.2.2⟩
  exact fun i => (e _ (.inl (Nat.add_lt_add_left i.isLt _))).trans (r.table i)

theorem output (g : Fill.Free C B (area M S)) :
    Fill.Free (bare C N) (B ∘ proj N) (M ∘ proj N) :=
  let l : Fill.Free C B M := sub g (fun _ => le_rfl)
    (fun _ => Nat.add_le_add_left (Nat.le_add_right ..) _)
  ⟨fun h => l.place h,fun h e => l.keep h e⟩

end BOne.Arrays.Iter
