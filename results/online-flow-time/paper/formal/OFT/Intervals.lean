module

public import OFT.Main

/-! The interval comparison in the related-work discussion. Public
metadata in this auxiliary game consists only of two interval endpoints.
All values between them are allowed. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory
open scoped Classical ENNReal
universe u
variable {slot early : Bool} {μ : ℝ}

def intervals (slot early : Bool) (μ : ℝ) : Problem :=
  ⟨slot,.lists early,fun I => ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b ≤ μ*a ∧
    (slot = true → NatTime a ∧ NatTime b) ∧
    ∀ i, I.table i = [a,b] ∧ a ≤ I.p i ∧ I.p i ≤ b ∧
      (slot = true → NatTime (I.r i) ∧ NatTime (I.p i))⟩

def keepEnds {ι : Type} (I : Input ι) : Input ι :=
  { I with table := fun i => [(I.table i).headD 0,(I.table i).sum] }

theorem endpoints_fixed {ι : Type} {m : ℕ} {I : Input ι}
    (h : (listProblem slot early true m μ).accepts I) (hμ : 1 ≤ μ) :
    (intervals slot early μ).accepts (keepEnds I) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact ⟨1,1,by norm_num,le_rfl,by simpa,fun _ => ⟨NatTime.one,NatTime.one⟩,fun i => isEmptyElim i⟩
  | inr he =>
    obtain ⟨k⟩ := he
    obtain ⟨t,ht⟩ := h.2.1 k
    obtain ⟨g,hg⟩ := h.2.2 rfl
    have he (i : ι) : I.table i = t.gaps := (hg i).trans ((hg k).symm.trans ht)
    have hp := (Positive.cons_iff.mp t.positive).1
    refine ⟨t.first,t.gaps.sum,hp,(Entry.first.bounds t.positive).2,t.span,?_,?_⟩
    · intro hs
      have hn : Integral t.gaps := by rw [←ht];exact ((h.1.1 k).2.2.2 hs).2
      exact ⟨hn _ (by simp [Table.gaps]),hn.sum⟩
    · intro i
      have hx : Entry t.gaps (I.p i) := by rw [←he i];exact h.1.has i
      have hv := hx.bounds t.positive
      exact ⟨by simp [keepEnds,he,Table.gaps],hv.1,hv.2,fun hs => (h.1.grid hs).rp _⟩

theorem drop_interior {m : ℕ} {P : Policy} (hμ : 1 ≤ μ) (a : Admissible (intervals slot early μ) P) :
    Admissible (listProblem slot early true m μ) (⟨fun I => P.run (keepEnds I)⟩ : Policy) := by
  constructor
  · intro ι ft I hi
    exact a.legal _ (endpoints_fixed hi hμ)
  · intro ι κ ft ft' I J hi hj t he
    refine a.online _ _ (endpoints_fixed hi hμ) (endpoints_fixed hj hμ) _ ?_
    have pair {i : ι} {j : κ}
        (e : MatchJob (.lists early) I J (P.run (keepEnds I)) (P.run (keepEnds J)) t i j) :
        MatchJob (.lists early) (keepEnds I) (keepEnds J)
          (P.run (keepEnds I)) (P.run (keepEnds J)) t i j := by
      have h : I.table i = J.table j := e.data
      exact ⟨e.name,e.release,e.done,by change [(I.table i).headD 0,(I.table i).sum] =
        [(J.table j).headD 0,(J.table j).sum]; rw [h]⟩
    exact ⟨fun i hx => (he.forth i hx).imp (fun _ => pair),fun j hx => (he.back j hx).imp (fun _ => pair)⟩

def suppress (hμ : 1 ≤ μ) (Z : Randomized.{u} (intervals slot early μ)) (m : ℕ) :
    Randomized.{u} (listProblem slot early true m μ) where
  Ω := Z.Ω
  space := Z.space
  ν := Z.ν
  prob := Z.prob
  alg w := ⟨fun I => (Z.alg w).run (keepEnds I)⟩
  valid w := drop_interior hμ (Z.valid w)
  cost I hi := Z.cost (keepEnds I) (endpoints_fixed hi hμ)

theorem interval_lower (slot early : Bool) (hμ : 1 ≤ μ) :
    ENNReal.ofReal μ ≤ randCR.{u} (intervals slot early μ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt μ
  have hm' : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m from hμ.trans hm.le)
  have h := main_lower.{u} hm' hμ slot early true
  rw [min_eq_right hm.le] at h
  refine le_iInf fun Z => h.trans ((iInf_le _ (suppress hμ Z m)).trans ?_)
  refine iSup_le fun ι => iSup_le fun ft => iSup_le fun I => iSup_le fun hi => ?_
  exact le_iSup_of_le ι (le_iSup_of_le ft (le_iSup_of_le (keepEnds I)
    (le_iSup_of_le (endpoints_fixed hi hμ) le_rfl)))

end OFT
