import RP.SF165.Stop.Mixed.Demand
import RP.SF165.Stop.Mixed.Anchors

/-! In an irregular chamber the extra small rate follows one direct
speaker. The two last-name rails are actual carriers. Unless the second
request is made, at least one unretained participant has no taxable rail. -/

namespace R65.Stop.Mixed
noncomputable section
open Finset R67 R67.Era R67.Era.Season R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (mixed nc splitPart doublePart withinOwners waiting
  stranded realUse θ switchable)
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Crown V}
    {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
    {Q : Partition V}


def speaking (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (o : Occ V E) := if (kept g P F h T o).card = 0 then 0 else Cfg.doc

theorem free_tax (hj : J ∈ unheld g P F h T o) :
    tax a p o J ≤ Cfg.due := by
  rw [tax,ite_eq_right (at_free.mp hj).2]
  split
  · exact le_rfl
  decide +kernel

theorem free_zero (hj : J ∈ unheld g P F h T o) (he : letter g o (p J) = 0) :
    tax a p o J = 0 := by simp [tax,(at_free.mp hj).2,he]

theorem late_zero (hj : Brief.foreign a J (letter g o)) (ho : o ∈ book g T) :
    tax a p o J = 0 ∧ closePair g P F o.1 (adj a z) J = 0 := by
  have ht : ¬ count g P F o.1 J ≤ a.cap J := fun h => hj.2
    ⟨o.1,(at_book.mp ho).1,o.2,(at_book.mp ho).2,rfl,h⟩
  have hn : count g P F o.1 J ≠ 2 := fun he => ht (he.trans_le (two_le.trans (a.low _)))
  simp [tax,closePair,ht,hn]

theorem tax_total (ho : o ∈ book g T) :
    (∑ J ∈ owners g P F (letter g o),tax a p o J) ≤ speaking g P F h T o +
      ∑ J ∈ unheld g P F h T o, tax a p o J := by
  rw [sum_cases (P:=P) (F:=F) (h:=h) ho]
  have he : (∑ J ∈ seniorAt g P F h T o, tax a p o J) = 0 := by
    apply sum_eq_zero
    intro J hj
    obtain ⟨_,hn,hj⟩ := at_high.mp hj
    simp only [tax,ite_eq_left hj,hn.ne',false_and,ite_false]
  rw [he,add_zero]
  apply add_le_add _ le_rfl
  let I := direct g P F o.1 o.2
  have hh : (∑ J ∈ kept g P F h T o, tax a p o J) =
      ∑ J ∈ kept g P F h T o, if I=J then Cfg.doc else 0 := by
    apply sum_congr rfl
    intro J hj
    obtain ⟨_,he,hh⟩ := at_low.mp hj
    simp [tax,he,hh,I]
  rw [hh,sum_ite_eq,speaking]
  by_cases hn : (kept g P F h T o).card = 0
  · rw [ite_eq_left hn,card_eq_zero.mp hn,ite_eq_right (notMem_empty _)]
  rw [ite_eq_right hn]
  split
  · exact le_rfl
  decide +kernel

theorem no_track (a : Season.Scene g P F h Y T) (ho : o ∈ book g T) (hp : Rails.Last g P F T p)
    (hc : nc g P F o = 2) (hn : ¬mandatory g P F h T p o) :
    ∃ J ∈ unheld g P F h T o, letter g o (p J) = 0 := by
  obtain ⟨J,K,hne,he⟩ := card_eq_two.mp
    (show (owners g P F (letter g o)).card = 2 from hc)
  have ha : ∃ H ∈ owners g P F (letter g o), letter g o (p H) = 0 := by
    by_contra! hs
    exact hn ⟨J,K,he,hne,.inl ⟨hs J (by simp [he]),hs K (by simp [he])⟩⟩
  obtain ⟨H,hH,hz⟩ := ha
  refine ⟨H,at_free.mpr ⟨hH,?_⟩,hz⟩
  intro hh
  have h₂ := Brief.owner_here ho hH
  rcases h₂.eq_or_lt with h₂|h₂
  · have hv := hp H ⟨o.1,(at_book.mp ho).1,h₂ ▸ (by decide : 0<2)⟩
    exact terminal_present a.clock (at_book.mp ho).1
      (at_book.mp ho).2 hH h₂.symm hv hz
  exact hn (mandate hc hH fun _ _ _ => .inr (.inr (.inr ⟨h₂,hh⟩)))

theorem unrequested (ho : o ∈ book g T) (hp : Rails.Last g P F T p)
    (hc : nc g P F o = 2) (hn : ¬mandatory g P F h T p o) :
    (∑ J ∈ unheld g P F h T o, tax a p o J) ≤
      (((unheld g P F h T o).card-1:ℕ):ℚ)*Cfg.due := by
  obtain ⟨J,hj,he⟩ := no_track a ho hp hc hn
  let B := unheld g P F h T o
  rw [←add_sum_erase _ _ hj,free_zero hj he,zero_add]
  have hb := sum_le_sum (s:=B.erase J) fun K hk => free_tax (a:=a) (p:=p)
    (show K ∈ B from (mem_erase.mp hk).2)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hj] at hb
  exact hb

end
end R65.Stop.Mixed
