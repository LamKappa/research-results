import RP.SF85.LeafCost
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

namespace Trim
variable {z : V → ℚ} {f : V → ℚ → ℚ} {c c' : ℚ}


def optimal (A : Finset V) (F : Finset E) (p : V → ℚ) (f : V → ℚ → ℚ) (z : V → ℚ) :=
  possible A p z ∧
    ∀ d, possible A p d → forestCost g A F f z ≤ forestCost g A F f d

def restore (p : V → ℚ) (f : V → ℚ → ℚ) := fun x => best p x (f x)

omit [DecidableEq V] [DecidableEq E] in
theorem restore_ok (A : Finset V) (p : V → ℚ) (f : V → ℚ → ℚ) :
    optimal g A ∅ p f (restore p f) := by
  refine ⟨fun _ _ => best_mem _ _ _,?_⟩
  intro d hd
  unfold forestCost
  exact add_le_add (sum_le_sum fun _ hx => best_le _ _ _ (hd _ hx)) (by simp)

theorem lifted (h : Leaf g F x v i) (hs : g.vertices F ⊆ A)
    (he : optimal g (A.erase x) (F.erase i) p (updated g p f x v i) z) :
    optimal g A F p f (extend g p f x v i z) := by
  constructor
  · intro w hw
    unfold extend
    by_cases he' : w=x
    · subst w
      rw [Function.update_self]
      exact best_mem _ _ _
    rw [Function.update_of_ne he']
    exact he.1 w (mem_erase.mpr ⟨he',hw⟩)
  intro d hd
  rw [extend_price h hs]
  exact (he.2 d (fun w hw => hd _ (mem_erase.mp hw).2)).trans (decrease h hs hd f)

def leaves (F : Finset E) :=
  ((univ : Finset V) ×ˢ univ ×ˢ F).filter (fun t => Leaf g F t.1 t.2.1 t.2.2)

theorem leaf_available (hf : g.forest F) (hn : F.Nonempty) : (leaves g F).Nonempty := by
  obtain ⟨x,v,i,h⟩ := take_leaf g hf hn
  exact ⟨(x,v,i),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_univ _,h.edge⟩⟩,h⟩⟩

omit [DecidableEq V] [DecidableEq E] in
theorem leaf_size (F : Finset E) :
    (leaves g F).card ≤ Fintype.card V*(Fintype.card V*F.card) := by
  unfold leaves
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_product,card_univ]

/-- One table per removed leaf. Pointwise table entries are defined on
the common palette and the backtrace requests only these entries. -/
def solve (p : V → ℚ) : ℕ → Finset E → (V → ℚ → ℚ) → V → ℚ
  | 0,_,f => restore p f
  | n+1,F,f =>
    if hh : (leaves g F).Nonempty then
      let w := hh.choose
      extend g p f w.1 w.2.1 w.2.2
        (solve p n (F.erase w.2.2) (updated g p f w.1 w.2.1 w.2.2))
    else restore p f

theorem solve_ok (p : V → ℚ) (n : ℕ) (hf : g.forest F) (hs : g.vertices F ⊆ A)
    (hn : F.card ≤ n) (f : V → ℚ → ℚ) :
    optimal g A F p f (solve g p n F f) := by
  induction n generalizing A F f with
  | zero =>
    have h := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [solve,h]
    exact restore_ok _ _ _ _
  | succ n ih =>
    rw [solve]
    split
    next hh =>
      let w := hh.choose
      have h : Leaf g F w.1 w.2.1 w.2.2 := (mem_filter.mp hh.choose_spec).2
      have hl := card_lt_card (erase_ssubset h.edge)
      exact lifted g h hs (ih (g.forest_sub hf (erase_subset _ _)) (h.remain hs)
        (by omega) _)
    next hh =>
      have h : F=∅ := not_nonempty_iff_eq_empty.mp (mt (leaf_available g hf) hh)
      rw [h]
      exact restore_ok _ _ _ _

end Trim

end
end R85.Net

