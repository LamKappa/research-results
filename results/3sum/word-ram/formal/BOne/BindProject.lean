import BOne.TurnLink
/-! The selector program is obtained from one pair of charged emitter
branches covering every prefix for this design. Its instruction code,
word bound, time exponent and cutoff are fixed before all list data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 10240
namespace BOne.Main
open Word3 Word3.Ram Word3.Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

/-- Physical obligation. The engine in the return equation is fixed to
the direct mathematical specification by exactness, not given as a
callable operation. -/
structure TrialSource (T : Setup.Rig κ p m k) (w : ℕ) where
  code : Code
  K : ℕ
  degree : ℕ
  clock : ℕ
  cutoff : ℕ
  run : ∀ (x : Setup.Data T w) (q : Mask x) (W : ℕ), cutoff ≤ x.n →
    (x.n+2)^degree ≤ W →
    (x.turn q).Panels (T.settings.groupsOnly x.copies) K W
      (charge (x.turn q).n ((x.turn q).z^Physical.Task.steps) clock) code

structure Picker (T : Setup.Rig κ p m k) (w : ℕ) where
  code : Code
  d : ℕ
  e : ℕ
  N : ℕ
  run : ∀ (x : Setup.Data T w) (q : Mask x) (W : ℕ) (y : Store), N ≤ x.n →
    (x.n+2)^d ≤ W → (Setup.job x q).Given y → Ram.Fits W y →
    ∃ out t, Run (x.inst.tape x.n) (inputWords x.n) (unit x) W code y out t ∧
      t ≤ charge x.n (cost x) e ∧ Product x q out

theorem picker (A : TrialSource T w) : Nonempty (Picker T w) := by
  obtain ⟨d,u,h⟩ := Physical.Task.grant (p:=p) (m:=m) (k:=Size.order)
    (B:=Size.fixedBase κ) (κ:=κ) (g:=w) (q:=Size.invSlack) A.K A.clock A.code
  refine ⟨⟨Physical.Task.code p Size.order (Size.fixedBase κ) κ A.K A.code,
    max d A.degree,0,max u A.cutoff,?_⟩⟩
  intro x c W y hn hw given safe
  let j := x.turn c
  have paid := A.run x c W ((le_max_right ..).trans hn)
    ((raised (size_two _) (le_max_right ..)).trans hw)
  have he := T.settings.groups_exact x.fitted.spos
  obtain ⟨out,t,r,fee,reg,hf⟩ := h j W y ((le_max_left ..).trans hn)
    ((raised (size_two _) (le_max_left ..)).trans hw) given safe (j.supplied _ he paid)
  exact ⟨out,t,same_store x c r,same_clock x c fee,⟨W,same_region x c reg⟩,fixed_ready x c hf⟩

end BOne.Main
