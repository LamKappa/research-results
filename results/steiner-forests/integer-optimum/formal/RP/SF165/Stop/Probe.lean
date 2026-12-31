import RP.SF165.Stop.Bids

/-! Read the stored two-port proof at the prescribed root and use the
same branch improvement as in the unrooted search whenever it fires. -/

namespace R65.Stop.Leaf
noncomputable section
open Finset R67 R67.Net R67.Net.Band
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F : Finset E} {S B U : Finset V} {x y : V}
    {p q : V → ℚ} {M : Finset (E ⊕ V)} {Z : Finset (V ⊕ V)}

abbrev Hit (V E : Type) := Bool × Finset E × Finset V

def hit (g : Net V E D) (N : Finset E) (S : Finset V) (p q : V → ℚ)
    (x : V) (fee : ℚ) (r : Hit V E) : Prop :=
  if r.1 then accepted g N S q x fee r.2.1 r.2.2
  else opening g N S p q r.2.1 r.2.2

def read (w : Desk.Printed (V ⊕ V) (E ⊕ V)) (x : V) (fee : ℚ) : Finset (Hit V E) :=
  let r := Sum.inl x
  if w.quotes = ∅ then
    if w.toll r r < -fee then
      {(true,(w.file r r).items.toLeft,(w.file r r).names.toRight)}
    else ∅
  else w.quotes.image fun e => (false,e.1.toLeft,e.2.toRight)

variable {w : Desk.Printed (V ⊕ V) (E ⊕ V)} {k : ℕ} {fee : ℚ}

theorem read_correct (hq : ∀ v ∈ S, q v ≤ p v) (hz : ∀ v ∈ Z, 0 < pay p S v)
    (hw : Desk.Done (graph g p q) (attach N univ) (pay p S) k Z w)
    {r : Hit V E} (hr : r ∈ read w x fee) :
    hit g N S p q x fee r := by
  unfold read at hr
  dsimp only at hr
  split at hr
  next he =>
    obtain ⟨_,_,d,⟨ht,hf⟩,_⟩ := hw.certified he
    split at hr
    next hc =>
      have hb := (hf (.inl x) (.inl x) (walk_self ..)).toValid
      rw [ht] at hb
      simp only [insert_eq_of_mem (mem_singleton_self _)] at hb
      obtain rfl := mem_singleton.mp hr
      exact accepted_of_file hq hz hb hc
    exact (notMem_empty _ hr).elim
  next =>
    obtain ⟨⟨M',Z'⟩,hh,rfl⟩ := mem_image.mp hr
    exact opening_of_gain hq (hw.honest.backed M' Z' hh)

omit [Fintype V] in
theorem blank_quote (he : read w x fee = ∅) : w.quotes = ∅ ∧ -fee ≤ w.toll (.inl x) (.inl x) := by
  unfold read at he
  dsimp only at he
  split at he
  next h =>
    split at he
    next => exact (singleton_ne_empty _ he).elim
    next hn => exact ⟨h,le_of_not_gt hn⟩
  next h => exact (h (image_eq_empty.mp he)).elim

variable [QCode V] [QCode E]

def test (g : Net V E D) (N : Finset E) (S : Finset V) (p q : V → ℚ)
    (x : V) (fee : ℚ) (k : ℕ) :=
  (univ : Finset (Desk.Test (V ⊕ V))).biUnion fun i =>
    read (Desk.trial (graph g p q) (attach N univ) (pay p S) k i) x fee

theorem test_good (hp : ∀ v, 0 ≤ p v) (hq : ∀ v ∈ S, q v ≤ p v)
    (hk : Enough shifts k)
    {r : Hit V E} (hr : r ∈ test g N S p q x fee k) :
    hit g N S p q x fee r := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
  exact read_correct hq (fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).2.1)
    (Desk.trial_ok _ _ (pay_nn hp S) hk i) hi

theorem failed_at (hp : ∀ v, 0 ≤ p v) (hq : ∀ v ∈ S, q v ≤ p v)
    (hk : Enough shifts k) (he : test g N S p q x fee k = ∅)
    (i : Desk.Test (V ⊕ V)) (hS : B ⊆ S) (hi : leaves B ⊆ Desk.area (pay p S) i)
    (hf : F ⊆ N) (hw : ∀ v ∈ B, g.walk F x v) :
    (∑ v ∈ B, q v) ≤ g.bill F + fee + 3*Δ*(∑ v ∈ B, p v) := by
  have h₀ : read (Desk.trial (graph g p q) (attach N univ) (pay p S) k i) x fee = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact notMem_empty r (he ▸ (show r ∈ test g N S p q x fee k from
      mem_biUnion.mpr ⟨i,mem_univ _,hr⟩))
  obtain ⟨he₀,hfee⟩ := blank_quote h₀
  obtain ⟨_,_,d,⟨ht,_⟩,_,hd⟩ := (Desk.trial_ok (graph g p q)
    (attach N univ) (pay_nn hp S) hk i).certified he₀
  have hl := hd _ _ _ _ hi (reaches hf hw (fun _ hv => hq _ (hS hv)))
  rw [ht,reduced,pay_total hS] at hl
  linarith only [hfee,hl]

end
end R65.Stop.Leaf
