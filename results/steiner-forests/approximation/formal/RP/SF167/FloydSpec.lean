import RP.SF167.BandSmall
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}


inductive Trip (g : Net V E D) (N : Finset E) (q : V → V → ℚ) : V → V → ℚ → Prop
  | stay (x : V) : Trip g N q x x 0
  | go {x y : V} (route : g.walk N x y) : Trip g N q x y (q x y)
  | thenGo {x y w : V} {a b : ℚ} (first : Trip g N q x y a) (last : Trip g N q y w b) :
      Trip g N q x w (a+b)

omit [DecidableEq V] in
theorem Trip.reach (h : Trip g N q x y a) : g.walk N x y := by
  induction h with
  | stay => exact g.walk_self _ _
  | go h => exact h
  | thenGo _ _ ih ik => exact g.walk_trans ih ik

omit [DecidableEq V] in
theorem Trip.nn (h : Trip g N q x y a)
    (h0 : ∀ x y, g.walk N x y → 0 ≤ q x y) : 0 ≤ a := by
  induction h with
  | stay => exact le_rfl
  | go h => exact h0 _ _ h
  | thenGo _ _ ih ik => exact add_nonneg ih ik

structure Routes (g : Net V E D) (N : Finset E) (q : V → V → ℚ)
    (S : Finset V) (f : V → V → ℚ) : Prop where
  real : ∀ x y, g.walk N x y → Trip g N q x y (f x y)
  arc : ∀ x y, g.walk N x y → f x y ≤ q x y
  diag : ∀ x, f x x ≤ 0
  triangle : ∀ v ∈ S, ∀ x y, g.walk N x v → g.walk N v y → f x y ≤ f x v + f v y

def relax (g : Net V E D) (N : Finset E) (f : V → V → ℚ) (v x y : V) :=
  if g.walk N x v ∧ g.walk N v y then min (f x y) (f x v + f v y) else f x y

variable {f : V → V → ℚ}

omit [DecidableEq V] in
theorem relax_le (g : Net V E D) (N : Finset E) (f : V → V → ℚ) (v x y : V) :
    relax g N f v x y ≤ f x y := by
  unfold relax; split
  · exact min_le_left _ _
  · exact le_rfl

omit [DecidableEq V] in
theorem relax_via (f : V → V → ℚ) (hx : g.walk N x v) (hy : g.walk N v y) :
    relax g N f v x y ≤ f x v + f v y := by
  rw [relax,ite_eq_left ⟨hx,hy⟩]
  exact min_le_right _ _

omit [DecidableEq V] in
theorem relax_split (g : Net V E D) (N : Finset E) (f : V → V → ℚ) (v x y : V) :
    relax g N f v x y = f x y ∨
    g.walk N x v ∧ g.walk N v y ∧ relax g N f v x y = f x v + f v y := by
  unfold relax
  split
  next he =>
    rcases le_total (f x y) (f x v + f v y) with h|h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr ⟨he.1,he.2,min_eq_right h⟩
  · exact .inl rfl

theorem Routes.extend (h : Routes g N q S f) (v : V)
    (h0 : ∀ x y, g.walk N x y → 0 ≤ q x y) :
    Routes g N q (insert v S) (relax g N f v) := by
  have hp (x y) (hw : g.walk N x y) := (h.real x y hw).nn h0
  refine ⟨?_,fun x y hw => (relax_le _ _ _ _ _ _).trans (h.arc _ _ hw),
    fun x => (relax_le _ _ _ _ _ _).trans (h.diag x),?_⟩
  · intro x y hw
    rcases relax_split g N f v x y with he|⟨h1,h2,he⟩
    · rw [he]; exact h.real _ _ hw
    rw [he]; exact (h.real _ _ h1).thenGo (h.real _ _ h2)
  · intro w hw x y hx hy
    have diag := hp v v (g.walk_self _ _)
    rcases mem_insert.mp hw with hh|hh
    · subst w
      rw [show relax g N f v x v = f x v by
        rw [relax,ite_eq_left ⟨hx,g.walk_self _ _⟩,min_eq_left (le_add_of_nonneg_right diag)],
        show relax g N f v v y = f v y by
          rw [relax,ite_eq_left ⟨g.walk_self _ _,hy⟩,min_eq_left (le_add_of_nonneg_left diag)]]
      exact relax_via f hx hy
    rcases relax_split g N f v x w with h1|⟨h1,h2,h3⟩ <;>
      rcases relax_split g N f v w y with h4|⟨h4,h5,h6⟩
    · rw [h1,h4]
      exact (relax_le _ _ _ _ _ _).trans (h.triangle w hh x y hx hy)
    · rw [h1,h6]
      linarith only [relax_via f (g.walk_trans hx h4) h5,h.triangle w hh x v hx h4]
    · rw [h3,h4]
      linarith only [relax_via f h1 (g.walk_trans h2 hy),h.triangle w hh v y h2 hy]
    · rw [h3,h6]
      linarith only [relax_via f h1 h5,hp v w h2,hp w v h4]

def floyd (g : Net V E D) (N : Finset E) (q : V → V → ℚ) : List V → V → V → ℚ
  | [] => fun x y => if x=y then 0 else q x y
  | v::l => relax g N (floyd g N q l) v

theorem floyd_spec (h0 : ∀ x y, g.walk N x y → 0 ≤ q x y) (l : List V) :
    Routes g N q l.toFinset (floyd g N q l) := by
  induction l with
  | nil =>
    rw [List.toFinset_nil,floyd]
    constructor
    · intro x y h
      split
      next he => subst y; exact .stay x
      · exact .go h
    · intro x y h
      split
      · exact h0 _ _ h
      · exact le_rfl
    · simp
    · simp
  | cons v l ih =>
    rw [List.toFinset_cons,floyd]
    exact ih.extend v h0

variable [Fintype V]

def floydCost (g : Net V E D) (N : Finset E) (q : V → V → ℚ) :=
  floyd g N q univ.toList

theorem floyd_all (h0 : ∀ x y, g.walk N x y → 0 ≤ q x y) :
    Routes g N q univ (floydCost g N q) :=
  by simpa only [floydCost,toList_toFinset] using floyd_spec h0 univ.toList

omit [DecidableEq V] in
theorem shortest (hr : Routes g N q univ f) (h : Trip g N q x y a) : f x y ≤ a := by
  induction h with
  | stay x => exact hr.diag x
  | go h => exact hr.arc _ _ h
  | thenGo h k ih ik =>
    exact (hr.triangle _ (mem_univ _) _ _ h.reach k.reach).trans (add_le_add ih ik)

end Band
end
end R67.Net
