import BOne.SavedVec

/-! Guarantee control slots by enlarging the static scratch constant
in the incoming compilation result. This does not assume an extra
input promise on the user instance. -/
set_option autoImplicit false
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N M B S L : X → ℕ} {P : Goal X}

def enough (C : Context X) (k : ℕ) : Context X where
  n := C.n
  first := C.first
  fence := C.fence
  ready x D m := C.ready x D m ∧ k ≤ C.fence x
  stable := fun h e => ⟨C.stable h.1 e,h.2⟩

theorem prev (C : Context X) (k : ℕ) : Embeds (enough C k) C id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩

theorem enough_free (h : Fill.Free C B S) (k : ℕ) : Fill.Free (enough C k) B S :=
  ⟨fun r => h.place r.1,fun r a => ⟨h.keep r.1 a,r.2⟩⟩

theorem enlarge {k : ℕ} (h : Does (enough C k) N P) : Does C N P := by
  obtain ⟨c,b,w,e,f⟩ := h
  refine ⟨c,b+k,w,e,?_⟩
  intro x D m q
  have r := q.weaken (Nat.le_add_right b k) le_rfl
  exact f ⟨⟨q.data,(Nat.le_add_left ..).trans q.room⟩,r.room,r.cells,r.short,r.bound,r.valid⟩

theorem roomy {f : (x : X) → Fin (N x) → ℤ} (v : ℕ)
    (h : Does (enough C v) L (Done (enough C v) B S f)) :
    Does C L (Done C B S f) :=
  enlarge (k:=v) (h.imp fun _ r => ⟨r.1.1,r.2.1,r.2.2⟩)

end BOne.Arrays
