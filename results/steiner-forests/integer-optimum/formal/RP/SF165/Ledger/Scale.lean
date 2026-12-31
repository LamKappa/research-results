import RP.SF165.Ledger.PivotPayments

namespace R65.Rebate
open R67 R67.Era Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D} {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)

include hc hh in
theorem fav_time (hJ : Hold g P F h T J) (he : Fav g P F h T J) :
    age g P F T J ≤ g.publicTime P h (finalMask g P F T J) := by
  obtain ⟨d,hd⟩ := last_named (last hc hJ)
  rw [Fav,Pricing.priority,decide_eq_true_eq] at he
  have hl := Net.after_user (g:=g) (P:=P) (h:=h) hd
  rw [Net.death,use_name hc hh,(last_iff.mp hd).2] at hl
  exact hl.trans he.le

theorem tiny_le : Sale.tiny ≤ Cfg.δ := by
  have h : (1:ℚ) ≤ Supply.Grades.mStar+1 := by
    linarith only [Nat.cast_nonneg (α:=ℚ) Supply.Grades.mStar]
  calc
    Sale.tiny = Cfg.ε/(Supply.Grades.mStar+1:ℚ) := rfl
    _ ≤ Cfg.ε := div_le_self Cfg.ε_pos.le h
    _ ≤ _ := by norm_num [Cfg.ε,Cfg.δ]

include hc hf hs in
theorem name_or_direct (hb : b ∈ book g T) (hx : Receives g P F h T s b i) (hU : owners g P F i = {J})
    (hd : finalMask g P F T J d ≠ 0) :
    word g b.2 d ≠ 0 ∨
     (i = finalMask g P F T J ∧ Fav g P F h T J ∧ Direct g P F T J (word g b.2)) := by
  obtain ⟨ha,K,hK,hw⟩ := hx
  have he := singleton_inj.mp ((private_row hc hK hw).1.symm.trans hU)
  subst K
  rcases hw with h₁|⟨_,h₂,⟨h₃,h₄⟩|⟨h₃,_⟩⟩
  · rcases h₁.1 with hm|⟨_,h₃,_,hJ⟩
    case inr =>
      have ht := h₁.2.2.2.resolve_right (fun h => (by decide : (3:ℕ)≠2) (h₃.symm.trans h.1))
      exact Or.inl (terminal_present hc (at_book.mp hb).1 (at_book.mp hb).2 hJ ht hd)
    obtain ⟨e,hej,he'⟩ := ha
    have ht := true_projection hc hf hs hm hej
    rw [he',h₁.2.2.1] at ht
    have hB : g.owner P F e = J := (g.owned hf hs (mem_filter.mp hej).1
      (show s e d ≠ 0 by rw [he',h₁.2.2.1];exact hd)).symm.trans (last_iff.mp hd).1
    rw [hB] at ht
    left
    intro hn
    have h0 := congrFun ht d
    exact hd (h0.symm.trans (by simp [Net.isolate,hn]))
  · exact Or.inr ⟨h₃,h₂,h₄⟩
  · exact Or.inl (by rw [h₃]; exact hd)

def extraSource (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (J : Finset V) (i : Mask D) (b : Occ V E) :=
  i = finalMask g P F T J ∧ Fav g P F h T J ∧ Direct g P F T J (word g b.2)

include hc hh in
theorem outside (hJ : Hold g P F h T J) (i : Mask D) :
    (∑ b ∈ book g T with extraSource g P F h T J i b,b.1.len) ≤
      2*Supply.Grades.mStar*g.publicTime P h i := by
  by_cases he : i = finalMask g P F T J ∧ Fav g P F h T J
  · have hu : (book g T).filter (extraSource g P F h T J i) ⊆
        (book g T).filter (fun b => Direct g P F T J (word g b.2)) :=
      fun _ hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.2.2⟩
    have ht := (sum_le_sum_of_subset_of_nonneg (f:=fun b => b.1.len) hu
      fun b _ _ => b.1.pos.le).trans (direct_bound hc J)
    exact ht.trans (mul_le_mul_of_nonneg_left ((fav_time hc hh hJ he.2).trans_eq
      (congrArg (g.publicTime P h) he.1.symm)) (by positivity))
  · have hn : (book g T).filter (extraSource g P F h T J i) = ∅ :=
      eq_empty_of_forall_notMem fun _ hm => he ⟨(mem_filter.mp hm).2.1,(mem_filter.mp hm).2.2.1⟩
    rw [hn,sum_empty]
    exact mul_nonneg (by positivity) (g.public_nn ..)

end
end R65.Rebate
