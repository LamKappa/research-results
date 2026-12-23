module

public import OFT.Disclosure

/-! Both sequential lower bounds use only a common list in the
simulation. Each job has the same first positive length, and if an
estimate is disclosed, the same estimate. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u
variable {ι : Type} [Fintype ι] {M : Menu ι} {slot est : Bool}
  {m : ℕ} {μ : ℝ}

theorem Menu.step_interpret (hv : M.Valid slot)
    (hb : M.Bounded m μ) (est : Bool) :
    Menu.Interprets (steps slot est m μ) (M:=M) hv := by
  have hac (p : ι → ℝ) (hp : M.Has p) : (steps slot est m μ).accepts (Menu.realize hv hp) := by
    refine ⟨(Menu.realize_listed hv hp).grid,?_,?_⟩
    · intro i
      obtain ⟨g,hg⟩ := hb i
      exact (Menu.chain_spec hp i).1.length_le.trans (by rw [hg];exact g.count)
    · intro _ i
      rw [Menu.realize_p]
      obtain ⟨g,hg⟩ := hb i
      have he := hp i
      rw [hg] at he
      have h := he.bounds g.positive
      have hh : (Menu.realize hv hp).estimate i = g.first := by
        change (M.g i).head _ = _
        have hpre : g.gaps <+: M.g i := by rw [hg]
        exact Instance.same_head hpre (List.cons_ne_nil _ _) _
      rw [hh]
      exact ⟨(Positive.cons_iff.mp g.positive).1,h.1,h.2.trans g.span⟩
  refine ⟨hac,?_⟩
  intro P hP p q hp hq ha hb
  let I := Menu.realize hv hp
  let J := Menu.realize hv hq
  have ha' : Feasible I.r I.p (P.run I) := by unfold I;rw [Menu.realize_p];exact ha
  have hb' : Feasible J.r J.p (P.run J) := by unfold J;rw [Menu.realize_p];exact hb
  refine disclosure_blind ha' hb' (Menu.realize_listed hv hp)
    (Menu.realize_listed hv hq) rfl rfl ?_
  intro u hf he i
  have pair (j : ι) : MatchJob (.operations est) I J (P.run I) (P.run J) u j j :=
    ⟨rfl,rfl,Reports.of_feedback hf j,fun _ => rfl,fun v hv => he v hv j⟩
  exact hP.online I J (hac _ hp) (hac _ hq) u
    ⟨fun j _ => ⟨j,pair j⟩,fun j _ => ⟨j,pair j⟩⟩ i i rfl

theorem estimate_lower (hm : 1 ≤ m) (hμ : 1 ≤ μ) (slot : Bool) :
    ENNReal.ofReal (min (m:ℝ) μ) ≤ randCR.{u} (steps slot true m μ) := by
  refine rand_lower ?_
  intro C hc he Z
  obtain ⟨_,_,ι,ft,M,hv,hb,_,hd⟩ := joint_lower.{u} hm hμ he slot
  exact Menu.refutes Z hc hv hd (Menu.step_interpret hv hb true)

theorem no_estimate_lower (hm : 1 ≤ m) (slot : Bool) :
    ENNReal.ofReal (m:ℝ) ≤ randCR.{u} (steps slot false m 1) := by
  apply rand_lower
  intro C hc he Z
  obtain ⟨_,_,ι,ft,M,hv,hb,_,hd⟩ :=
    joint_lower.{u} hm (show 1 ≤ (m:ℝ) by exact_mod_cast hm) (lt_min he he) slot
  have h : Menu.Interprets (steps slot false m 1) (M:=M) hv := by
    have h' : ∀ h : M.Valid (steps slot false m (m:ℝ)).slot,
        Menu.Interprets (steps slot false m (m:ℝ)) h := fun h => Menu.step_interpret h hb false
    have same : steps slot false m (m:ℝ) = steps slot false m 1 := by
      simp [steps]
    rw [same] at h'
    exact h' hv
  exact Menu.refutes Z hc hv hd h

theorem T4_no_estimate (hm : 1 ≤ m) (slot : Bool) :
    let K := steps slot false m 1
    ENNReal.ofReal (m:ℝ) ≤ randCR.{u} K ∧ randCR.{u} K ≤ detCR K ∧
    detCR K ≤ ENNReal.ofReal (24*(1+(m:ℝ))) ∧
    Admissible K stackPolicy ∧ stackPolicy.Serial K ∧
    stackPolicy.worst K ≤ ENNReal.ofReal (24*(1+(m:ℝ))) := by
  have a := steps_admissible slot false m 1
  have h := steps_upper slot false m 1
  exact ⟨no_estimate_lower hm slot,rand_le_det _,(det_le a).trans h,a,stack_serial _,h⟩

end OFT
