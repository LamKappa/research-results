import BOne.WriteVec

/-! A computed vector as a temporary read-only table, not a lookup
primitive. Every read goes through the RAM load instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y}
    {B N S T U L : X → ℕ} {f : (x : X) → Fin (N x) → ℤ}

def Placed (C : Context X) (B : X → ℕ) {N : X → ℕ}
    (f : (x : X) → Fin (N x) → ℤ) (x : X) (D : Device) (m : Store) :=
  C.ready x D m ∧ C.fence x ≤ B x ∧ B x+N x ≤ D.words ∧ Fill.Installed m (B x) (f x)

def holding (C : Context X) (B : X → ℕ) {N : X → ℕ}
    (f : (x : X) → Fin (N x) → ℤ) : Context X where
  n := C.n
  first := C.first
  fence := C.fence
  ready := Placed C B f
  stable := by
    rintro x D m y ⟨h,lo,hi,t⟩ e
    exact ⟨C.stable h e,lo,hi,fun i => (e _ (.inr (by omega))).trans (t i)⟩

theorem forget (C : Context X) (B : X → ℕ) {N : X → ℕ} (f : (x : X) → Fin (N x) → ℤ) :
    Embeds (holding C B f) C id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun r => r.1⟩

theorem from_hold (h : Small C f) (b : NatFast C B) :
    Fill.Local (holding C B f) N f := by
  intro Y E π e i hi
  have t := (forget C B f).chain e
  apply Ram.Fast.load ((t.nat b).add hi)
  · intro y D m r
    obtain ⟨_,_,w,v⟩ := e.ready r
    exact ⟨(Nat.add_lt_add_left (i y).isLt _).trans_le w,v _⟩
  · obtain ⟨u,m⟩ := h.pull t
    exact ⟨u,fun _ => m _ _⟩

theorem keep_free (f : (x : X) → Fin (N x) → ℤ) (h : Fill.Free C B S)
    (ex : ∀ x, B x+S x ≤ U x ∨ U x+N x ≤ B x) :
    Fill.Free (holding C U f) B S := by
  refine ⟨fun r => h.place r.1,?_⟩
  rintro x D m y ⟨h₀,a,b,t⟩ e
  refine ⟨h.keep h₀ e,a,b,?_⟩
  intro i
  exact (e _ (by have := ex x;omega)).trans (t i)

theorem join {g : (x : X) → Fin (U x) → ℤ} {W : X → ℕ}
    (h : Can C S T f) (sm : Small C f) (hs : ∀ x, N x ≤ S x) (hw : NatFast C W)
    (consume : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
      Fill.Local E (N ∘ π) (fun y => f (π y)) →
      Can E (W ∘ π) (L ∘ π) (N:=U ∘ π) (fun y => g (π y))) :
    Can C (fun x => W x + S x) (fun x => T x + L x) g := by
  intro Y E π e b hb free
  let base := fun y => b y+W (π y)
  let subC := holding E base (N:=N ∘ π) (fun y => f (π y))
  have p : NatFast E base := hb.add (e.nat hw)
  have left : Fill.Free E base (S ∘ π) :=
    sub free (fun _ => Nat.le_add_right ..) (fun _ => (Nat.add_assoc ..).le)
  have right : Fill.Free E b (W ∘ π) :=
    sub free (fun _ => le_rfl) (fun _ => Nat.add_le_add_left (Nat.le_add_right ..) _)
  have access := forget E base (N:=N ∘ π) (fun y => f (π y))
  have ready : Fill.Free subC b (W ∘ π) :=
    keep_free (N:=N ∘ π) (fun y => f (π y)) right fun _ => .inl le_rfl
  have out : Can subC (W ∘ π) (L ∘ π) (N:=U ∘ π) (fun y => g (π y)) :=
    consume (e.chain access) (from_hold (sm.pull e) p)
  refine Does.seq (h e p left) (out.at_base (access.nat hb) ready)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro y D m z _ r
    obtain ⟨a,c⟩ := left.place r.1
    exact ⟨r.1,a,(Nat.add_le_add_left (hs _) _).trans c,r.2.2⟩
  · intro y D m z u _ a c
    refine ⟨c.1.1,?_,c.2.2⟩
    intro j lo hi
    change j < b y ∨ b y + (W (π y)+S (π y)) ≤ j at hi
    have g₁ : j < b y ∨ b y+W (π y) ≤ j := by omega
    have g₂ : j < base y ∨ base y+S (π y) ≤ j := by unfold base;omega
    exact (c.2.1 j lo g₁).trans (a.2.1 j lo g₂)

end BOne.Arrays
