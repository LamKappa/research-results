import RP.SF167.LaterSolo
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

variable {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)


def receiver (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) (i : Mask D) :=
  (∃ e ∈ g.crossingSet F (Net.tag b.2), s e = i) ∧
  ∃ J, chosenLast g P F h T J ∧
    ((b ∈ allMixed g P F T ∧ g.width F (Net.tag b.2) ≤ 3 ∧
       count g P F b.1 J=2 ∧ i=finalMask g P F T J) ∨
     (g.width F (Net.tag b.2)=2 ∧ word g b.2=finalMask g P F T J ∧
      Pricing.priority g P h (finalMask g P F T J)=true ∧
      PairedSeat g P F T J i ∧ ε*age g P F T J ≤ g.publicTime P h i))

def payees (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) :=
  univ.filter (receiver g P F h T s b)

def portion (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) :=
  if b ∈ allMixed g P F T then
    if b ∈ allPairs g P F T (word g b.2) then
      if (payees g P F h T s b).card ≤ 1 then (1:ℚ) else 1/2
    else 2/3
  else 1

def extras (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) (i : Mask D) :=
  if i ∈ payees g P F h T s b then portion g P F h T s b * b.1.len else 0

theorem at_tilt (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) :
    0 < portion g P F h T s b ∧ portion g P F h T s b ≤ 1 := by
  unfold portion
  split_ifs <;> norm_num

theorem pay_iff :
    0 < extras g P F h T s b i ↔ receiver g P F h T s b i := by
  unfold extras
  have hn := mul_pos (at_tilt g P F h T s b).1 b.1.pos
  simp [payees]
  split <;> simp_all only [iff_false,not_lt,le_refl]

theorem receivers_fit : (payees g P F h T s b).card ≤ g.width F (Net.tag b.2) := by
  have h₀ : payees g P F h T s b ⊆ (g.crossingSet F (Net.tag b.2)).image s :=
    fun _ hi => mem_image.mpr (mem_filter.mp hi).2.1
  exact (card_le_card h₀).trans card_image_le

theorem split_budget (hb : b ∈ allPairs g P F T j) (L : Finset (Mask D)) :
    ∑ i ∈ L,extras g P F h T s b i ≤ b.1.len := by
  obtain ⟨hm,he⟩ := pair_to_mixed hb
  obtain ⟨_,p,q,ht⟩ := mem_filter.mp (mem_filter.mp hb).1
  have hp : (payees g P F h T s b).card ≤ 2 := receivers_fit.trans_eq ht.full.1
  change word g b.2 = j at he
  have hk : b ∈ allPairs g P F T (word g b.2) := he.symm ▸ hb
  let W := L.filter fun i => i ∈ payees g P F h T s b
  have hs : W.card ≤ (payees g P F h T s b).card := card_le_card (fun _ h => (mem_filter.mp h).2)
  rw [show (∑ i ∈ L, extras g P F h T s b i)=
     W.card * (portion g P F h T s b*b.1.len) by
       simp only [extras,←sum_filter,sum_const,nsmul_eq_mul,W]]
  rw [portion,ite_eq_left hm,ite_eq_left hk,←mul_assoc]
  apply mul_le_of_le_one_left b.1.pos.le
  split
  next hi =>
    rw [mul_one]
    exact_mod_cast (hs.trans hi)
  have hl : (W.card : ℚ) ≤ 2 := by exact_mod_cast hs.trans hp
  linarith only [hl]

include hc in
theorem source_name (hy : receiver g P F h T s b i) :
    ∃ J, owners g P F i = {J} ∧ retained g P F h T J ∧
    ε*age g P F T J ≤ g.publicTime P h i ∧ i ∈ g.labels P h ∧
    (i=finalMask g P F T J ∨ (Pricing.priority g P h (finalMask g P F T J) = true ∧
      PairedSeat g P F T J i)) := by
  obtain ⟨_,J,hJ,h₁|h₂⟩ := hy
  · rw [h₁.2.2.2]
    exact ⟨_,last_private (qualified hc hJ).1,qualified hc hJ,hJ.2,last_posted hc (qualified hc hJ).1,Or.inl rfl⟩
  exact ⟨_,pair_private h₂.2.2.2.1,qualified hc hJ,h₂.2.2.2.2,pair_posted hc h₂.2.2.2.1,
    Or.inr ⟨h₂.2.2.1,h₂.2.2.2.1⟩⟩

include hc hf hs in
theorem mentions_last (hb : b ∈ book g T) (hy : receiver g P F h T s b i)
    (ho : owners g P F i = {J}) (hd : finalMask g P F T J d ≠ 0) :
    word g b.2 d ≠ 0 := by
  obtain ⟨ht,K,hK,h₁|h₂⟩ := hy
  · have hsEq := h₁.2.2.2
    rw [hsEq,last_private (qualified hc hK).1] at ho
    have he := singleton_inj.mp ho
    subst K
    obtain ⟨hr,hu⟩ := at_book.mp hb
    have ht : J ∈ owners g P F (word g b.2) := by
      obtain ⟨e,he,he'⟩ := ht
      have ha := true_projection hc hf hs h₁.1 he
      rw [he',h₁.2.2.2] at ha
      have hJ : g.owner P F e = J := (g.owned hf hs (mem_filter.mp he).1
        (show s e d ≠ 0 by rw [he',h₁.2.2.2]; exact hd)).symm.trans (last_iff.mp hd).1
      rw [←hJ,←ownership_eq,ha]
      exact fun h => hd (congrFun h d)
    exact terminal_present hc hr hu ht h₁.2.2.1 hd
  have he := singleton_inj.mp ((pair_private h₂.2.2.2.1).symm.trans ho)
  subst K
  rw [h₂.2.1]
  exact hd

end
end R67.Era
