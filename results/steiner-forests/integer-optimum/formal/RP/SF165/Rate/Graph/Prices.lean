import RP.SF165.Rate.Graph.LocalCuts
import RP.SF165.Rate.Graph.Box
import RP.SF165.Rate.Graph.Toggle

namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E} {A : Finset E}

def useRate (G : Ends V E) (v : E → M) (h e : E) : ℚ :=
  if e=h then 1 else if Buddy v h e then 1/2 else if v e ∈ whole v h then 0
  else if Strong G h e then 1/3 else 1/4

theorem rate_range (G : Ends V E) (v : E → M) (h e : E) :
    0 ≤ useRate G v h e ∧ useRate G v h e ≤ 1 := by
  unfold useRate
  split_ifs <;> norm_num

theorem wall_price (c : Code G v) (hb : Buddy v h e) : useRate G v h e = 1/2 := by
  obtain ⟨i,hi⟩ := hb
  rw [useRate,ite_eq_right (c.buddy_sep hi).1,ite_eq_left (show Buddy v h e from ⟨i,hi⟩)]

theorem visible_price (G : Ends V E) (he : e ∈ visible v h A) :
    useRate G v h e = if Strong G h e then 1/3 else 1/4 := by
  have hh := not_or.mp (mt mem_rim.mpr (visible_not_rim he))
  rw [useRate,ite_eq_right hh.1,ite_eq_right hh.2,ite_eq_right (visible_mem.mp he).2]

theorem wall_flip (c : Code G v) (b : E → Bit) (he : e ∈ wallsOn v h A) :
    flip b (useRate G v h) e = 1/2 := by
  unfold flip
  rw [wall_price c (mem_filter.mp he).2]
  split <;> norm_num

theorem use_flip (G : Ends V E) (b : E → Bit) (he : e ∈ visible v h A) :
    1/4 ≤ flip b (useRate G v h) e := by
  unfold flip
  rw [visible_price G he]
  split_ifs <;> norm_num

theorem flip_nonneg (G : Ends V E) (v : E → M) (h : E) (b : E → Bit) (e : E) :
    0 ≤ flip b (useRate G v h) e := by
  unfold flip
  split <;> linarith only [rate_range G v h e]

theorem many (c : Code G v) (b : E → Bit)
    (hcard : 4 ≤ 2*(wallsOn v h A).card + (visible v h A).card) :
    1 ≤ ∑ i ∈ A,flip b (useRate G v h) i := by
  let X := wallsOn v h A
  let Y := visible v h A
  have hd : Disjoint X Y := disjoint_left.mpr fun _ hx hy =>
    visible_not_rim hy (mem_rim.mpr (.inr (mem_filter.mp hx).2))
  have hsub : X ∪ Y ⊆ A := union_subset (filter_subset ..) (filter_subset ..)
  have ha : ∑ i ∈ X, flip b (useRate G v h) i = X.card*(1/2:ℚ) := by
    rw [sum_congr rfl (g:=fun _ => 1/2) (fun _ hi => wall_flip c b hi), sum_const,nsmul_eq_mul]
  have hb : Y.card*(1/4:ℚ) ≤ ∑ i ∈ Y, flip b (useRate G v h) i := by
    have he := sum_le_sum (s:=Y) (fun _ hi => use_flip G b hi)
    rwa [sum_const,nsmul_eq_mul] at he
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => flip_nonneg ..))
  rw [sum_union hd,ha]
  have hh : (4:ℚ) ≤ 2*X.card + Y.card := by exact_mod_cast hcard
  linarith only [hb,hh]

theorem lonely (c : Code G v) (b : E → Bit) {S : Finset V}
    (hn : (visible v h (G.cut S)).card ≤ 3)
    (hb : Bare v h (G.cut S)) (hh : h ∈ G.cut S) :
    1 ≤ ∑ i ∈ G.cut S, flip b (useRate G v h) i := by
  obtain ⟨hc,hs⟩ := bare_h c hb hn hh
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show visible v h (G.cut S) ⊆ G.cut S from filter_subset ..) (fun _ _ _ => flip_nonneg ..))
  apply sum_thirds _ _ hc.ge
  intro i hi
  unfold flip
  rw [visible_price G hi,ite_eq_left (hs i hi)]
  split <;> norm_num

theorem remote (c : Code G v) (b : E → Bit) {S : Finset V}
    (h₀ : G.parity S b = 1) (hb : Bare v h (G.cut S)) (hh : h ∉ G.cut S) :
    1 ≤ ∑ i ∈ G.cut S, flip b (useRate G v h) i := by
  let A := G.cut S
  let B := visible v h A
  let w := flip b (useRate G v h)
  obtain ⟨i,hi,he⟩ : ∃ i ∈ A,b i ≠ 0 := by
    by_contra! hu
    have hh : ∑ i ∈ A,b i = 0 := sum_eq_zero hu
    exact one_ne_zero (h₀.symm.trans hh)
  by_cases hB : i ∈ B
  · have hsub : B ⊆ A := filter_subset ..
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => flip_nonneg ..))
    rw [← add_sum_erase _ _ hB]
    have hx : w i = 1 - (if Strong G h i then 1/3 else 1/4) := by
      rw [show w i = 1-useRate G v h i from ite_eq_right he,visible_price G hB]
    have hcost : ((B.erase i).card:ℚ)*(1/4) ≤ ∑ j ∈ B.erase i,w j := by
      have hl := sum_le_sum (s:=B.erase i) (fun j hj => use_flip G b (mem_of_mem_erase hj))
      rw [sum_const,nsmul_eq_mul] at hl
      exact hl
    change 1 ≤ w i + ∑ j ∈ B.erase i,w j
    rw [hx]
    by_cases h₂ : B.card ≤ 2
    · obtain ⟨hsize,hsmall⟩ := bare_away c hb ⟨i,hi⟩ h₂ hh
      rw [ite_eq_right (hsmall i hB)]
      have hc : (B.erase i).card=1 := by rw [card_erase_of_mem hB];exact congrArg (· - 1) hsize
      rw [hc,Nat.cast_one] at hcost
      linarith only [hcost]
    have hu : (2:ℚ) ≤ (B.erase i).card := by
      exact_mod_cast (show 2 ≤ (B.erase i).card by rw [card_erase_of_mem hB];omega)
    split <;> linarith only [hcost,hu]
  have hne : i ≠ h := fun e => hh (e ▸ hi)
  have hz : v i ∈ whole v h := by
    by_contra hn
    exact hB (visible_mem.mpr ⟨hi,hn⟩)
  have hw : flip b (useRate G v h) i = 1 := by
    simp [flip,useRate,he,hne,hb _ hi,hz]
  exact hw.symm.trans_le (single_le_sum (fun j _ => flip_nonneg G v h b j) hi)

theorem Code.hull (c : Code G v) (h : E) : InHull G (useRate G v h) := by
  apply hull_of (rate_range G v h)
  intro b S hs
  by_cases hm : 4 ≤ 2*(wallsOn v h (G.cut S)).card + (visible v h (G.cut S)).card
  · exact many c b hm
  have hb := no_walls c (lt_of_not_ge hm)
  by_cases he : h ∈ G.cut S
  · exact lonely c b (by omega) hb he
  exact remote c b hs hb he

theorem Code.open_bridge [Fintype V] (c : Code G v) (h : E) :
    ∃ p : Law (M →ₗ[Bit] Bit),
      p.Supports (fun f => f (v h)=1 ∧ ∀ i ∈ spine v h, f (v i)=0) ∧
      ∀ i,p.avg (fun f => oneBit (f (v i))) = useRate G v h i := by
  obtain ⟨p,hp⟩ := c.read_law (c.hull h)
  refine ⟨p,?_,hp⟩
  intro j hj
  constructor
  · exact pinned (p:=p) (b:=1) (f:=fun f : M →ₗ[Bit] Bit => f (v h))
      ((hp h).trans (by simp [useRate,oneBit])) j hj
  intro e he
  obtain ⟨hn,hv⟩ := (mem_filter.mp he).2
  have ht := not_or.mp (mt mem_rim.mpr hn)
  exact pinned (p:=p) (b:=0) (f:=fun f : M →ₗ[Bit] Bit => f (v e))
    ((hp e).trans (by simp [useRate,oneBit,ht.1,ht.2,hv])) j hj

end
end R65.Rate.Graph
