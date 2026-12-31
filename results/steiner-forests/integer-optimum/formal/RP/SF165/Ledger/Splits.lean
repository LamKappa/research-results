import RP.SF165.Ledger.Payees

/- Split and direct rules using the occurrence ledger in v3 VoucherTypes. -/
namespace R65.Rebate
open Finset R67 R67.Era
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


def pool (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) :=
  univ.filter (Receives g P F h T s b)

def cut (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) :=
  if b ∈ allMixed g P F T then
    if b ∈ allPairs g P F T (word g b.2) then
      if (pool g P F h T s b).card ≤ 1 then (1:ℚ) else 1/2
    else 2/3
  else 1

def extra (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) (i : Mask D) :=
  if i ∈ pool g P F h T s b then cut g P F h T s b * b.1.len else 0

theorem at_tilt (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) :
    0 < cut g P F h T s b ∧ cut g P F h T s b ≤ 1 := by
  unfold cut
  split_ifs <;> norm_num

theorem pay_iff :
    0 < extra g P F h T s b i ↔ Receives g P F h T s b i := by
  unfold extra
  have hn := mul_pos (at_tilt g P F h T s b).1 b.1.pos
  simp [pool]
  split <;> simp_all only [iff_false,not_lt,le_refl]

theorem size : (pool g P F h T s b).card ≤ g.width F (Net.tag b.2) := by
  have h₀ : pool g P F h T s b ⊆ (g.crossingSet F (Net.tag b.2)).image s :=
    fun _ hi => mem_image.mpr (mem_filter.mp hi).2.1
  exact (card_le_card h₀).trans card_image_le

theorem split_budget (hb : b ∈ allPairs g P F T j) (L : Finset (Mask D)) :
    ∑ i ∈ L,extra g P F h T s b i ≤ b.1.len := by
  obtain ⟨hm,he⟩ := pair_to_mixed hb
  obtain ⟨_,p,q,ht⟩ := mem_filter.mp (mem_filter.mp hb).1
  have hp : (pool g P F h T s b).card ≤ 2 := size.trans_eq ht.full.1
  change word g b.2 = j at he
  have hk : b ∈ allPairs g P F T (word g b.2) := he.symm ▸ hb
  let W := L.filter fun i => i ∈ pool g P F h T s b
  have hs : W.card ≤ (pool g P F h T s b).card := card_le_card (fun _ h => (mem_filter.mp h).2)
  rw [show (∑ i ∈ L, extra g P F h T s b i)=
     W.card * (cut g P F h T s b*b.1.len) by
       simp only [extra,←sum_filter,sum_const,nsmul_eq_mul,W]]
  rw [cut,ite_eq_left hm,ite_eq_left hk,←mul_assoc]
  apply mul_le_of_le_one_left b.1.pos.le
  split
  next hi =>
    rw [mul_one]
    exact_mod_cast (hs.trans hi)
  have hl : (W.card : ℚ) ≤ 2 := by exact_mod_cast hs.trans hp
  linarith only [hl]

end
end R65.Rebate
