module

public import OFT.T4
public import OFT.Visible

/-! Fixed first operation and fixed certified estimate in the
sequential lower bound, even for strategies specialized to this
restriction. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u

def sharedSteps (slot est : Bool) (m : ℕ) (μ : ℝ) : Problem :=
  ⟨slot,.operations est,fun I => (steps slot est m μ).accepts I ∧
    ∃ x : ℝ, ∀ i, I.first i = x ∧ (est = true → I.estimate i = x)⟩

theorem Menu.shared_interpret {ι : Type} [Fintype ι] {M : Menu ι} {m : ℕ} {μ : ℝ} {slot : Bool}
    (hv : M.Valid slot) (t : Table m μ) (ht : M.Common t.gaps) (est : Bool) :
    Menu.Interprets (sharedSteps slot est m μ) (M:=M) hv := by
  have he := Menu.step_interpret hv (m:=m) (μ:=μ) (fun i => ⟨t,ht i⟩) est
  have h0 (p : ι → ℝ) (hp : M.Has p) :
      (sharedSteps slot est m μ).accepts (Menu.realize hv hp) := by
    refine ⟨he.1 p hp,t.first,?_⟩
    intro i
    have h1 : t.gaps <+: M.g i := by rw [ht]
    have h2 : (M.g i).head (hv i).2.2.1 = t.first :=
      Instance.same_head h1 (List.cons_ne_nil _ _) _
    exact ⟨(Instance.same_head (Menu.chain_spec hp i).1 (Menu.chain_spec hp i).2.1
      (hv i).2.2.1).symm.trans h2,fun _ => h2⟩
  refine ⟨h0,?_⟩
  intro P hP p q hp hq ha hb
  let I := Menu.realize hv hp
  let J := Menu.realize hv hq
  have ha' : Feasible I.r I.p (P.run I) := by unfold I;rw [Menu.realize_p];exact ha
  have hb' : Feasible J.r J.p (P.run J) := by unfold J;rw [Menu.realize_p];exact hb
  refine disclosure_blind ha' hb' (Menu.realize_listed hv hp)
    (Menu.realize_listed hv hq) rfl rfl ?_
  intro u hf hd i
  have pair (j : ι) : MatchJob (.operations est) I J (P.run I) (P.run J) u j j :=
    ⟨rfl,rfl,Reports.of_feedback hf j,fun _ => rfl,fun v hv => hd v hv j⟩
  exact hP.online I J (h0 _ hp) (h0 _ hq) u
    ⟨fun j _ => ⟨j,pair j⟩,fun j _ => ⟨j,pair j⟩⟩ i i rfl

theorem T4_shared {m : ℕ} {μ : ℝ} (hm : 1 ≤ m) (hμ : 1 ≤ μ) (slot : Bool) :
    ENNReal.ofReal (min (m:ℝ) μ) ≤ randCR.{u} (sharedSteps slot true m μ) := by
  refine rand_lower ?_
  intro C hc he Z
  obtain ⟨t,_,ι,ft,M,hv,_,hh,hd⟩ := joint_lower.{u} hm hμ he slot
  exact Menu.refutes Z hc hv hd (Menu.shared_interpret hv t hh true)

end OFT
