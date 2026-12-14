import BF.Weights
import EF.Upper

/-! Distinct intervals of uncovered weight for ordinary Best-Fit.
The history lemma is one-sided: only the newer bin need be deficient. -/
noncomputable section
namespace OBP.BF
open EF.Batch Multiset

def Reject (b c : Bag) := mass b < 10 → ∀ x ∈ b, 1 < c.sum + x

variable {b c : Bag} {l : List Bag}

theorem light (hp : Positive b) (hn : b ≠ 0) (hm : mass b < 10) :
    b.sum + smallest b ≤ 1 := by
  apply le_of_not_gt
  exact fun h => hm.not_ge (heavy hp hn (fun _ hx => (minimum_of_member hx).2) h)

theorem order (hp : Positive b) (hn : b ≠ 0) (hm : mass b < 10) (hr : Reject b c) :
    b.sum < c.sum := by
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero hn
  linarith only [light hp hn hm,hr hm _ (minimum_of_member hx).1]

theorem invariant (h : Plain bf l) : l.Pairwise Reject := by
  induction h with
  | nil => exact .nil
  | fresh _ _ _ block ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun c hc _ y hy => by rw [mem_singleton.mp hy]; exact block c hc, ih⟩
  | @reuse p q b s pre hs _ _ _ choose ih =>
    obtain ⟨hl,ht,hcross⟩ := List.pairwise_append.mp ih
    obtain ⟨hb,hq⟩ := List.pairwise_cons.mp ht
    refine List.pairwise_append.mpr ⟨hl,List.pairwise_cons.mpr ⟨?_,hq⟩,?_⟩
    · intro c hc hL y hy
      rw [mass_cons] at hL
      have hm : mass b < 10 := by linarith [price_nn hs]
      rcases mem_cons.mp hy with rfl|hy
      · have mb : b ∈ p ++ b::q := by simp
        have strict := order (pre.legal b mb).1 (nonempty_bins pre b mb) hm (hb c hc)
        exact lt_of_not_ge (fun fit => strict.asymm (choose c hc fit))
      exact hb c hc hm y hy
    intro a ha d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · intro hh y hy
      rw [sum_cons]
      linarith only [hcross a ha b (by simp) hh y hy,hs]
    exact hcross a ha d (by simp [hd])

theorem boundaries (hb : Positive b) (nb : b ≠ 0) (hc : Positive c) (nc : c ≠ 0)
    (ub : mass b < 10) (uc : mass c < 10) (hr : Reject b c) :
    price (smallest c) + (10 - mass c) ≤ price (smallest b) := by
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero nb
  obtain ⟨y,hy⟩ := exists_mem_of_ne_zero nc
  have m := (minimum_of_member hx).1
  have fit := hr ub _ m
  have inc : smallest c ≤ smallest b := by linarith only [fit, light hc nc uc]
  let a := smallest c
  obtain ⟨r,eq⟩ := exists_cons_of_mem (show a ∈ c from (minimum_of_member hy).1)
  have hp : Positive (smallest b ::ₘ r) :=
    forall_mem_cons.mpr ⟨hb _ m,fun z hz => hc z (by rw [eq]; exact mem_cons_of_mem hz)⟩
  have low : ∀ z ∈ smallest b ::ₘ r, a ≤ z :=
    forall_mem_cons.mpr ⟨inc,fun z hz => (minimum_of_member
      (show z ∈ c by rw [eq]; exact mem_cons_of_mem hz)).2⟩
  have big : 1 < (smallest b ::ₘ r).sum + a := by
    rw [eq,sum_cons] at fit
    rw [sum_cons]; linarith
  have heavy' := heavy hp (by simp) low big
  rw [mass_cons] at heavy'
  change price a + (10 - mass c) ≤ _
  rw [eq,mass_cons]
  linarith

def left (b : Bag) := price (smallest b)
def right (b : Bag) := left b + (10 - mass b)

theorem uncovered (h : Plain bf l) :
    (l.map (fun b => max 0 (right b - left b))).sum ≤ 10 := by
  have L (b : Bag) (hb : b ∈ l) : 0 ≤ left b ∧ left b ≤ mass b := by
    obtain ⟨x,hx⟩ := exists_mem_of_ne_zero (nonempty_bins h _ hb)
    have m := (minimum_of_member hx).1
    exact ⟨price_nn ((h.legal _ hb).1 _ m),item (h.legal _ hb).1 m⟩
  apply EF.disjoint_sum left right l _ (by norm_num) (fun b hb => (L b hb).1)
  · intro b hb _; unfold right; linarith [(L b hb).2]
  apply (invariant h).imp_of_mem
  intro b c hb hc hr
  by_cases ub : mass b < 10
  · by_cases uc : mass c < 10
    · exact min_le_of_right_le (le_max_of_le_left (boundaries (h.legal _ hb).1
        (nonempty_bins h _ hb) (h.legal _ hc).1 (nonempty_bins h _ hc) ub uc hr))
    exact min_le_of_right_le (le_max_of_le_right (by unfold right; linarith))
  exact min_le_of_left_le (le_max_of_le_left (by unfold right; linarith))

theorem ordinary (h : Plain bf l) : 10*(l.length:ℝ) ≤ 10 + (l.map mass).sum := by
  have claim (s : List Bag) :
      10*(s.length:ℝ) ≤ (s.map (fun b => max 0 (right b - left b))).sum + (s.map mass).sum := by
    induction s with
    | nil => simp
    | cons b s ih =>
      have le : 10-mass b ≤ max 0 (right b-left b) :=
        le_max_of_le_right (by unfold right; linarith)
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.map_cons,
        List.sum_cons,List.sum_cons]
      linarith only [ih,le]
  linarith only [claim l,uncovered h]

end OBP.BF
