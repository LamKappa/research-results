import BOne.CapacityInput

/-! Specialize the local array program to every trial. No trial
requires the final projection to have been accepted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8500
namespace BOne.Window.Body
open Word3 Word3.Ram Word3.Rank.Deploy Preview
variable {κ p m k w U a b c phase v : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

private theorem binary {y : ℤ} {n d : ℕ} (e : y=0 ∨ y=1) :
    y.natAbs ≤ (n+2)^d := by
  have h := Nat.pow_pos (by omega : 0 < n+2) (n:=d)
  rcases e with rfl|rfl
  · exact Nat.zero_le _
  · exact h

variable (A : Body T w U) (x : Original p m κ w)
theorem trial (ready : x.Ready A.K v) (hd : (x.n+2)^A.degree ≤ v)
    (hr : x.s = Size.blocks p m k Size.invSlack x.n)
    (P : Projection x a b c) (ha : a ≤ Size.high m x.s)
    (hb : b ≤ Size.middle m x.s) (hc : c ≤ Size.rest m x.s)
    (small : Small x (a:=a) (b:=b) (c:=c) P)
    (F : Respond p a) (correct : ∀ z ∈ x.job.D.target, ∀ e f g,
      F z e f g = sumAt x.job.D P z e f g) :
    x.PanelRun (b:=b) (c:=c) P phase F A.K v
      (charge x.n (x.z^Physical.Task.steps) A.price) A.actual := by
  intro f g u h safe
  have hs := transient x ready (a:=a) ha
  have loc := small_zip x ((Nat.le_add_right _ _).trans hs)
    (x.square (i:=Physical.Task.span) (by decide))
  let r : Page T w U := ⟨x,hr,a,b,c,P,ha,hb,hc,small,x.job.weights,x.job.work a,
    h.start,h.limit,loc,f,g,fun _ => binary (h.binaryA _),fun _ => binary (h.binaryB _)⟩
  have m : r.Stored u :=
    ⟨h.fixed.inputs,h.fixed.saved,h.labels,h.counts,h.weights,h.scratch,h.left,h.right⟩
  obtain ⟨y,t,run,fee,ans,frame,fixed⟩ := A.serve r
    (x.job.machine (x.z^Physical.Task.span) v) u ready.small hd hs ready.fit.toFits.width m safe
  refine ⟨y,t,run,fee,?_,frame,fixed⟩
  intro i hi e
  exact (ans i hi e).trans (correct (x.x.C i) (Grouped.key_mem x.x.C i) e f g).symm

theorem trials (ready : x.Ready A.K v) (hd : (x.n+2)^A.degree ≤ v)
    (hr : x.s = Size.blocks p m k Size.invSlack x.n) :
    x.Panels (T.settings.groupsOnly x.s) A.K v
      (charge x.n (x.z^Physical.Task.steps) A.price) A.actual := by
  have e := T.settings.groups_exact x.ready.size.spos
  constructor
  · intro i j Q phase _ hi hj
    exact A.trial x (b:=j) (c:=0) ready hd hr Q hi hj (Nat.zero_le _) (Or.inl rfl) _
      (fun z _ => early_ok _ _ _ _ e rfl z)
  · intro c P h b
    exact A.trial x (b:=Size.middle m x.s) (c:=c) ready hd hr P le_rfl le_rfl h
      (tint_small x h P b) _ (fun z hz l f g => (late_ok _ _ _ _ e b z hz l f g).1)

include A in
theorem first : Nonempty (Main.TrialSource T w) := by
  obtain ⟨d,u,r⟩ := Physical.Task.ready_for (p:=p) (m:=m) (k:=Size.order)
    (B:=Size.fixedBase κ) (κ:=κ) (g:=w) (q:=Size.invSlack) A.K
  refine ⟨⟨A.actual,A.K,max A.degree d,A.price,u,?_⟩⟩
  intro x q W hn hw
  exact A.trials (x.turn q) (r _ _ hn ((raised (size_two _) (le_max_right ..)).trans hw))
    ((raised (size_two _) (le_max_left ..)).trans hw) (rounded x q)

end BOne.Window.Body
