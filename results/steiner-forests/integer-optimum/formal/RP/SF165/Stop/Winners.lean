import RP.SF165.Stop.Cells
import RP.SF167.Codec
import Mathlib.Order.Prod.Lex.Basic

/-! Fix one strict order of the original prizes, including the tie
break at the designated first two. Later cuts keep this same order. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

structure Preference (V : Type) where
  key : V → ℚ ×ₗ (ℕ ×ₗ List ℚ)
  injective : Function.Injective key

namespace Preference
variable {u : Preference V}

def ordered (u : Preference V) (p : V → ℚ) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, u.key x ≤ u.key y → p x ≤ p y

def best (u : Preference V) (A : Finset V) (r : V) :=
  r ∈ A ∧ ∀ v ∈ A, u.key v ≤ u.key r

def winners (u : Preference V) (s : I → Finset V) (E : Finset I) (A : Finset V) :=
  A.filter fun x => ∀ y ∈ A, Same s E x y → u.key y ≤ u.key x

omit [DecidableEq V] [DecidableEq I] in
theorem sub (u : Preference V) (s : I → Finset V) (E : Finset I) (A : Finset V) :
    u.winners s E A ⊆ A := filter_subset _ _

omit [DecidableEq V] [DecidableEq I] in
theorem apart (u : Preference V) (s : I → Finset V) (E : Finset I) (A : Finset V) :
    Apart s E (u.winners s E A) := by
  intro x hx y hy he
  obtain ⟨hx',h₁⟩ := mem_filter.mp hx
  obtain ⟨hy',h₂⟩ := mem_filter.mp hy
  exact u.injective (le_antisymm (h₂ _ hx' he.symm) (h₁ _ hy' he))

omit [DecidableEq V] [DecidableEq I] in
theorem represents (u : Preference V) (s : I → Finset V) (E : Finset I) (A : Finset V) :
    Represents s E A (u.winners s E A) := by
  intro x hx
  obtain ⟨y,hy,hmax⟩ := exists_max_image (cell s E A x) u.key ⟨x,cell_at _ _ hx⟩
  obtain ⟨ha,he⟩ := mem_filter.mp hy
  exact ⟨y,mem_filter.mpr ⟨ha,fun _ hv h => hmax _ (mem_filter.mpr
    ⟨hv,h.symm.trans he⟩)⟩,he.symm⟩

omit [DecidableEq V] [DecidableEq I] in
theorem keeps (hr : R ⊆ E) (hx : x ∈ u.winners s R A)
    (hb : B ⊆ A) (hv : x ∈ B) : x ∈ u.winners s E B :=
  mem_filter.mpr ⟨hv,fun _ hy he => (mem_filter.mp hx).2 _ (hb hy) (he.sub hr)⟩

omit [DecidableEq V] [DecidableEq I] in
theorem best.wins (h : u.best A x) (s : I → Finset V) (E : Finset I)
    (hb : B ⊆ A) (hx : x ∈ B) : x ∈ u.winners s E B :=
  mem_filter.mpr ⟨hx,fun _ hy _ => h.2 _ (hb hy)⟩

omit [DecidableEq V] in
theorem best_in (u : Preference V) (h : A.Nonempty) : ∃ x, u.best A x :=
  exists_max_image _ _ h

omit [DecidableEq V] in
theorem best.peak (h : u.best A x) (hu : u.ordered p A) (hp : 0 ≤ p x) :
    peak p A = p x :=
  le_antisymm (peak_le hp (fun _ hv => hu _ hv _ h.1 (h.2 _ hv))) (le_peak _ h.1)

omit [DecidableEq V] in
theorem ordered.shrink (h : u.ordered p A) (hb : B ⊆ A) : u.ordered p B :=
  fun _ hx _ hy => h _ (hb hx) _ (hb hy)

variable [QCode V]

def by_prize (p : V → ℚ) (f : V → ℕ) : Preference V where
  key x := toLex (p x,toLex (f x,QCode.word x))
  injective := by
    intro x y h
    exact QCode.sep (congrArg (fun t : ℚ ×ₗ (ℕ ×ₗ List ℚ) => (ofLex (ofLex t).2).2) h)

omit [DecidableEq V] in
theorem by_prize_valid (p : V → ℚ) (f : V → ℕ) (A : Finset V) :
    (by_prize p f).ordered p A := by
  intro x _ y _ h
  exact (Prod.Lex.le_iff.mp h).elim (fun h => h.le) (fun h => h.1.le)

omit [DecidableEq V] in
theorem by_prize_best {f : V → ℕ} (hx : x ∈ A) (hp : ∀ v ∈ A, p v ≤ p x)
    (hf : ∀ v ∈ A, v ≠ x → f v < f x) :
    (by_prize p f).best A x := by
  refine ⟨hx,?_⟩
  intro v hv
  rcases eq_or_ne v x with rfl|hne
  · exact le_rfl
  apply Prod.Lex.le_iff.mpr
  rcases (hp _ hv).eq_or_lt with eq|lt
  · exact .inr ⟨eq,Prod.Lex.le_iff.mpr (.inl (hf _ hv hne))⟩
  exact .inl lt

end Preference

end
end R65.Stop.Cut
