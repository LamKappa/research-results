import RP.SF167.BandRoad
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}


variable {f : Table g N p (L ∪ H)}

theorem block_ready (hs : Spaced p L H k) (hf : f.Short k)
    (hL : R ⊆ L ∪ H) (hm : k ≤ (R ∩ H).card) (hu : (R ∩ H).card ≤ 3*k)
    (hr : g.rooted N x (insert y R) c) :
    f.arc (peak p (L ∪ H)) x y ≤ reduced p R c := by
  have hh := hs.batch _ (inter_subset_right (s₁:=R)) hm
  have he := hf _ _ _ _ hL hu hr
  unfold Table.arc
  linarith only [hh,he]

def Remainder (g : Net V E D) (N : Finset E) (p : V → ℚ) (H : Finset V)
    (k : ℕ) (x : V) (S : Finset V) (u : ℚ) :=
  ∃ R ⊆ S, (R ∩ H).card < k ∧ ∃ a, g.rooted N x R a ∧ reduced p R a ≤ u

/-- A closed side branch with k to 3k marks can be discarded. Its
comparison cost pays all the forgone discounts. -/
theorem prune_now (hs : Spaced p L H k) (hf : f.Short k)
    (hr : R ⊆ S) (hl : S ⊆ L ∪ H) (hu : (R ∩ H).card ≤ 3*k)
    (h : g.rooted N x R c) (he : reduced p R c ≤ u) :
    Remainder g N p H k x S u := by
  rcases lt_or_ge (R ∩ H).card k with h1|h1
  · exact ⟨R,hr,h1,c,h,he⟩
  have hh := block_ready hs hf (hr.trans hl) h1 hu h.head
  have h0 := f.nonneg le_rfl (g.walk_self N x)
  exact ⟨∅,empty_subset _,by simpa using hs.pos,0,rooted.empty _ _ _,
    by simpa [reduced,value] using h0.trans (hh.trans he)⟩

theorem mark_count (h : Disjoint S T) (H : Finset V) :
    ((S ∪ T) ∩ H).card = (S ∩ H).card + (T ∩ H).card := by
  rw [show (S ∪ T) ∩ H = S ∩ H ∪ T ∩ H by ext; simp [or_and_right],card_union_of_disjoint
    (h.mono inter_subset_left inter_subset_left)]

theorem trim_tree (hs : Spaced p L H k) (hf : f.Short k)
    (h : g.RootCode N x S c) (hl : S ⊆ L ∪ H) :
    Remainder g N p H k x S (reduced p S c) := by
  induction h with
  | @spot x S h =>
    have h1 := card_le_card (inter_subset_left.trans h : S ∩ H ⊆ {x})
    rw [card_singleton] at h1
    have h2 := hs.pos
    exact prune_now hs hf (Subset.refl _) hl (by omega) (RootCode.spot h).real le_rfl
  | lift he _ ih =>
    obtain ⟨R,hR,hc,a,ha,h1⟩ := ih hl
    exact ⟨R,hR,hc,_,rooted.via he ha,by unfold reduced at h1 ⊢; linarith only [h1]⟩
  | fork _ _ hdis ih ik =>
    obtain ⟨R,hR,hc,a,ha,h1⟩ := ih (subset_union_left.trans hl)
    obtain ⟨B,hB,hB',t,ht,h2⟩ := ik (subset_union_right.trans hl)
    have hd := hdis.mono hR hB
    refine prune_now hs hf (union_subset_union hR hB) hl ?_ (ha.glue ht) ?_
    · rw [mark_count hd]; omega
    · rw [reduced_union hd,reduced_union hdis]
      exact add_le_add h1 h2

end Band
end
end R67.Net
