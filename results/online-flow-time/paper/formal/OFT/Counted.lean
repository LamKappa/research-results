module

public import OFT.PairGame

/-! Explicit count-aware corollaries. The only consistency requirement
here is across inputs on one fixed labeling domain, even if the mode
is sequential revelation. Both proofs allow time sharing. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open scoped ENNReal
variable {ι : Type} [Fintype ι]

def mode (sequential : Bool) :=
  if sequential then Info.operations false else Info.lists false

structure CountPolicy (ι : Type) [Fintype ι] (sequential : Bool) where
  run : Data ι → Run ι
  legal : ∀ D, Attempt false (release D) (size D) (run D)
  online : ∀ D E t, Aligned (mode sequential) (input D) (input E) (run D) (run E) t →
    ∀ i, (run D).y i t = (run E).y i t

def CountPolicy.lift {seq : Bool} (A : CountPolicy ι seq) : Deterministic ι where
  run := A.run
  physical := A.legal
  feedback D E ha hb t hd := by
    have hp := public_plan hd
    cases seq with
    | false =>
      intro u hu hf
      apply A.online
      exact aligned_lists (I:=input D) (J:=input E) rfl false (fun i hi =>
        hp i (hi.imp_right (fun h => h.imp (fun he => he.trans_le hu) (fun he => he.trans_le hu)))) hf
    | true =>
      have a : Feasible (input D).r (input D).p (A.run D) := by rw [input_p];exact ha
      have b : Feasible (input E).r (input E).p (A.run E) := by rw [input_p];exact hb
      refine disclosure_until a b (listed D false) (listed E false) hp ?_
      intro u hu hf hs
      have he (j : ι) (hj : (input D).r j < t ∨ (input E).r j < t) :
          MatchJob (.operations false) (input D) (input E) (A.run D) (A.run E) u j j :=
        ⟨rfl,(hp j (Or.inr hj)).1,Reports.of_feedback hf j,by simp,fun w hw => hs w hw j⟩
      apply A.online
      refine ⟨fun j hj => ⟨j,he j (Or.inl ?_)⟩,fun j hj => ⟨j,he j (Or.inr ?_)⟩⟩ <;>
        exact (hj.resolve_left (by simp [mode])).trans_le hu

theorem T6_known {δ : ℝ} (hδ : 0 < δ) :
    ∃ q M : ℕ, 0 < q ∧ 0 < M ∧ Fintype.card (Jobs q M) = 3*q+M ∧
      ∀ seq : Bool, ∀ A : CountPolicy (Jobs q M) seq, ∃ D,
        ENNReal.ofReal ((3-δ)*opt (release D) (size D)) < (A.run D).eFlow (release D) := by
  obtain ⟨q,M,hq,hm,hc,he⟩ := OFT.T6 hδ
  exact ⟨q,M,hq,hm,hc,fun _ A => he A.lift⟩

end OFT.Pair
