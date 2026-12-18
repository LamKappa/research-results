import RP.SF85.DeskSplice
namespace R85.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}


abbrev Sheet (V E : Type) := V → V → Claim V E

def Supports (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V)
    (m : V → V → ℚ) (f : Sheet V E) :=
  ∀ x y, g.walk N x y → Valid g N p L x {x,y} (m x y) (f x y)

def Backed (t : Table g N p L) (f : Sheet V E) :=
  ∀ x y, g.walk N x y → Ready g N p L x y (t.toll x y) (f x y)

def rows (g : Net V E D) (N : Finset E) :=
  (univ : Finset (V × V)).filter fun e => g.walk N e.1 e.2

def bids (g : Net V E D) (N : Finset E) (p : V → ℚ) (f : Sheet V E) :=
  (rows g N).biUnion fun e => inspect g p (f e.1 e.2)

def save (g : Net V E D) (f : Sheet V E) (x y : V) := shrink g (f x y)

theorem bid_bound (g : Net V E D) (N : Finset E) (p : V → ℚ) (f : Sheet V E) :
    (bids g N p f).card ≤ Fintype.card V * Fintype.card V * Fintype.card V := by
  have ha : (rows g N).card ≤ Fintype.card V * Fintype.card V :=
    (card_le_univ _).trans_eq (Fintype.card_prod _ _)
  exact (card_biUnion_le_card_mul (s:=rows g N) (f:=fun e => inspect g p (f e.1 e.2))
    (Fintype.card V) (fun _ _ => few g _ p)).trans (Nat.mul_le_mul_right _ ha)

omit [Fintype V] in
omit [QCode V] [QCode E] in
theorem Backed.supports (h : Backed t₀ f₀) : Supports g N p L t₀.toll f₀ :=
  fun _ _ h' => (h _ _ h').toValid

theorem Supports.sound (h : Supports g N p L m₀ f₀) (hb : (G,S) ∈ bids g N p f₀) :
    g.Gain N p G S := by
  obtain ⟨⟨x,y⟩,h1,h2⟩ := mem_biUnion.mp hb
  exact inspect_gain (h x y (mem_filter.mp h1).2) h2

theorem Supports.record (hp : ∀ v, 0 ≤ p v)
    (h : Supports g N p L m₀ f₀) (hb : bids g N p f₀ = ∅) :
    ∃ t : Table g N p L, t.toll = m₀ ∧ Backed t (save g f₀) := by
  have he (x y) (hw : g.walk N x y) : Ready g N p L x y (m₀ x y) (save g f₀ x y) := by
    refine inspect_ok hp (h x y hw) (eq_empty_iff_forall_notMem.mpr ?_)
    intro e hh
    have hh' : e ∈ bids g N p f₀ :=
      mem_biUnion.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hw⟩,hh⟩
    rw [hb] at hh'
    exact notMem_empty _ hh'
  exact ⟨⟨m₀,fun _ _ hw => (he _ _ hw).toValid.packed,fun _ _ hw => (he _ _ hw).floor hp⟩,rfl,he⟩
end Desk
end
end R85.Net.Band

