module

public import OFT.KnownCount

/-! Class statements and the transfer to at most two operations.
No assertion about randomized ratios of three is made. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset
open scoped ENNReal Classical

def pairClass : MenuClass := fun M => M.Bounded 2 (47/19) ∧ ∀ i, (M.g i).length = 2

variable {ι : Type} [Fintype ι] {slot : Bool} {D E : Data ι} {t : ℝ}
  {P : Policy} {K : Problem}

theorem exact_two (slot : Bool) (D : Data ι) : (lists slot false pairClass).accepts (input D) := by
  refine ⟨listed D slot,fun i => ?_,fun i => (D i).length⟩
  let o := D i
  have he : o.g.sum ≤ 47/19*o.a := by simp [Offer.g]; linarith [o.span]
  exact ⟨⟨o.a,[o.b-o.a],o.gpos,le_rfl,he⟩,rfl⟩

theorem two_ops (slot : Bool) (D : Data ι) : (steps slot false 2 1).accepts (input D) :=
  ⟨(listed D slot).grid,fun i => (D i).pre.length_le.trans (D i).length.le,by simp⟩

theorem public_plan (h : Public D E t) : Published false (input D) (input E) t := by
  intro i hi
  rcases h i with ⟨hr,ha,hb⟩|⟨hd,he⟩
  · refine ⟨hr,?_⟩
    change (D i).g = (E i).g
    rw [Offer.g,Offer.g,ha,hb]
  · rcases hi with h|h|h
    · contradiction
    · exact False.elim (hd.not_gt h)
    · exact False.elim (he.not_gt h)

theorem restrict (h : Admissible K P) (D : Data ι) (hd : K.accepts (input D)) :
    Attempt false (release D) (size D) (P.run (input D)) := by
  have he := h.legal _ hd
  rw [input_p] at he
  exact ⟨he.service,he.hit,by simp⟩

def in_lists (h : Admissible (lists slot false pairClass) P) (ι : Type) [Fintype ι] :
    Deterministic ι where
  run D := P.run (input D)
  physical D := restrict h D (exact_two slot _)
  feedback D E _ _ t hp v hv he i := by
    have hh : Published false (input D) (input E) v := fun j hj =>
      public_plan hp _ (hj.imp_right fun h =>
        h.imp (fun hu => hu.trans_le hv) (fun hu => hu.trans_le hv))
    exact h.online _ _ (exact_two slot D) (exact_two slot E) v
      (aligned_lists (I:=input D) (J:=input E) rfl false hh he) i i rfl

def in_steps (h : Admissible (steps slot false 2 1) P) (ι : Type) [Fintype ι] :
    Deterministic ι where
  run D := P.run (input D)
  physical D := restrict h D (two_ops slot _)
  feedback D E ha hb t hp := by
    have a : Feasible (input D).r (input D).p (P.run (input D)) := by rw [input_p];exact ha
    have b : Feasible (input E).r (input E).p (P.run (input E)) := by rw [input_p];exact hb
    refine disclosure_until a b (listed D slot) (listed E slot) (public_plan hp) ?_
    intro v hv hf hs i
    have he (j : ι) (hj : (input D).r j < t ∨ (input E).r j < t) :
        MatchJob (.operations false) (input D) (input E) (P.run (input D)) (P.run (input E)) v j j :=
      ⟨rfl,(public_plan hp j (Or.inr hj)).1,Reports.of_feedback hf j,
        by simp,fun w hw => hs w hw j⟩
    have hm : Aligned (.operations false) (input D) (input E)
        (P.run (input D)) (P.run (input E)) v := by
      refine ⟨fun j hj => ⟨j,he j (Or.inl ?_)⟩,fun j hj => ⟨j,he j (Or.inr ?_)⟩⟩ <;>
        exact (hj.resolve_left (by simp)).trans_le hv
    exact h.online _ _ (two_ops slot D) (two_ops slot E) v hm i i rfl

theorem det_lower (hs : ∀ P, Admissible K P → ∀ (ι : Type) [Fintype ι],
    (∀ D : Data ι, K.accepts (input D)) ∧
    ∃ A : Deterministic ι, ∀ D : Data ι, A.run D = P.run (input D)) :
    3 ≤ detCR K := by
  apply le_iInf
  intro P
  apply le_iInf
  intro hp
  by_contra! h
  have hn : P.worst K ≠ ⊤ := ne_top_of_lt h
  let C := (P.worst K).toReal
  have hc : 0 ≤ C := ENNReal.toReal_nonneg
  have hl : C < 3 := by
    simpa [C] using (ENNReal.toReal_lt_toReal hn (by norm_num :
      (3:ℝ≥0∞) ≠ ⊤)).mpr h
  obtain ⟨q,M,_,_,hg⟩ := loss C hc hl
  obtain ⟨he,A,ha⟩ := hs P hp (Jobs q M)
  obtain ⟨D,hD⟩ := hg A
  rw [ha] at hD
  have hh : P.worst K ≤ ENNReal.ofReal C := (ENNReal.ofReal_toReal hn).ge
  have hu : (P.run (input D)).eFlow (input D).r / ENNReal.ofReal (opt (input D).r (input D).p) ≤
      ENNReal.ofReal C :=
    (le_iSup_of_le (Jobs q M) (le_iSup_of_le inferInstance (le_iSup_of_le (input D)
      (le_iSup_of_le (he D) le_rfl))) : _ ≤ P.worst K).trans hh
  rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hc,input_p] at hu
  exact hD.not_ge hu

theorem T6_lists (slot : Bool) : 3 ≤ detCR (lists slot false pairClass) :=
  det_lower fun _ hp ι _ => ⟨exact_two slot, in_lists hp ι,fun _ => rfl⟩

theorem T6_steps (slot : Bool) : 3 ≤ detCR (steps slot false 2 1) :=
  det_lower fun _ hp ι _ => ⟨two_ops slot,in_steps hp ι,fun _ => rfl⟩

end OFT.Pair
