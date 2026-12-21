import Word3.TourRun

/-! A contiguous variable-size destination, separate from the scratch
prefix of the producing code. -/
set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C E H : Context X} {x : X} {D : Device} {m u v : Store}
    {a b k w n : ℕ} {L N F : X → ℕ}
namespace Fill
variable {B : X → ℕ} {f : (x : X) → Fin (N x) → ℤ}

structure Free (C : Context X) (B N : X → ℕ) : Prop where
  place : ∀ {x D m}, C.ready x D m → C.fence x ≤ B x ∧ B x + N x ≤ D.words
  keep : ∀ {x D m u}, C.ready x D m → Keep m u (B x) (B x + N x) → C.ready x D u

def Installed {n : ℕ} (m : Store) (p : ℕ) (f : Fin n → ℤ) := ∀ i, m (p+i.val) = f i

def Frame (C : Context X) (B N : X → ℕ) (x : X) (m u : Store) :=
  ∀ j, j < C.first ∨ C.fence x ≤ j → j < B x ∨ B x+N x ≤ j → u j = m j

structure State (C : Context X) (B : X → ℕ) {N : X → ℕ} (f : (x : X) → Fin (N x) → ℤ)
    (x : X) (D : Device) (m : Store) (i : ℕ) (u : Store) : Prop where
  data : C.ready x D u
  frame : Frame C B N x m u
  written : ∀ j : Fin (N x), i ≤ j.val → u (B x+j.val) = f x j

def tour (free : Free C B N) (f : (x : X) → Fin (N x) → ℤ) : Tour C N where
  state := State C B f
  change := by
    intro x D m i y z h k
    have hb := (free.place h.data).1
    exact ⟨C.stable h.data k,fun j l r => (k _ l).trans (h.frame j l r),
      fun j hj => (k _ (.inr (by omega))).trans (h.written j hj)⟩
  start := by
    intro x D m y h k
    exact ⟨C.stable h k,fun j l _ => k j l,fun j hj => (Nat.not_le.mpr j.isLt hj).elim⟩

theorem inside (free : Free C B N) (f : (x : X) → Fin (N x) → ℤ) :
    Embeds (tour free f).stage C (fun j => j.1.1) :=
  (tour free f).inside fun h => h.data

theorem location (free : Free C B N) (f : (x : X) → Fin (N x) → ℤ)
    {j D m} (h : (tour free f).stage.ready j D m) :
    B j.1.1 + j.1.2.val < D.words := by
  have bound := (free.place h.1.data).2
  exact (Nat.add_lt_add_left j.1.2.isLt _).trans_le bound

theorem advance (free : Free C B N) {j : Tour.Index N}
    (h : (tour free f).stage.ready j D m)
    (h' : Keep (set m (B j.1.1+j.1.2.val) (f j.1.1 j.1.2)) u
      (C.first+2) (C.fence j.1.1)) (room : C.first+2 ≤ B j.1.1) :
    (tour free f).next j D m u := by
  rcases j with ⟨⟨x,i⟩,orig⟩
  change Keep (set m (B x+i.val) (f x i)) u (C.first+2) (C.fence x) at h'
  change State C B f x D orig (i.val+1) m ∧ m C.first = i.val ∧ m (C.first+1) = 1 at h
  change C.first+2 ≤ B x at room
  have hb := (free.place h.1.data).1
  have ky : Keep m (set m (B x+i.val) (f x i)) (B x) (B x+N x) :=
    Keep.store _ _ (by omega) (by omega)
  refine ⟨⟨C.stable (free.keep h.1.data ky) (h'.expand (by omega) le_rfl),?_,?_⟩,?_,?_⟩
  · intro j hl hr
    exact (h' _ (by change j < C.first ∨ C.fence x ≤ j at hl;omega)).trans
      ((ky j hr).trans (h.1.frame j hl hr))
  · intro z hz
    change i.val ≤ z.val at hz
    apply (h' _ (.inr (show C.fence x ≤ B x+z.val by omega))).trans
    by_cases e : z=i
    · subst z;exact set_same ..
    · have hi : z.val ≠ i.val := fun he => e (Fin.ext he)
      exact (set_ne _ _ (by omega)).trans (h.1.written z (by omega))
  · exact (h' C.first (.inl (by omega))).trans ((set_ne _ _ (by omega)).trans h.2.1)
  · exact (h' (C.first+1) (.inl (by omega))).trans ((set_ne _ _ (by omega)).trans h.2.2)

end Fill
end Word3.Ram
