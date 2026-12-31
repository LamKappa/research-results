import RP.SF167.Execution
/-! Cost-adaptive compressed-support LP. All quantities obtained by
ordinary growth and the deterministic schedule are constants of these
linear constraints. At a node w is shared by every child. -/
namespace R67.LP
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype E] [DecidableEq E] [Fintype D]
    [Fintype V] [DecidableEq V]
    (a : Front E D) (g : Net V E D) (es : List E)

def y (P : Finset E) := g.publicTime P (g.ordinary es P)
def ticket (P : Finset E) (i : Slot) := (a P).billable g (y g es P) i
def child (P : Finset E) (i : Slot) := P ∪ (ticket a g es P i).buy

def lift : ℕ → Finset E → (E → ℚ) → Prop
  | 0,P,x => g.Supports P x
  | n+1,P,x => g.Supports P x ∧
     ∃ w : Mask D → ℚ, (a P).PublicRows g (g.ordinaryY es P) (g.value x) (y g es P) w ∧
     ∀ i : Slot, ∃ z : E → ℚ, (∀ e, z e ≤ x e) ∧
        g.value z + (∑ j ∈ (ticket a g es P i).claim, w j) ≤ g.value x ∧
        lift n (child a g es P i) z

def projection (z : E → ℚ) :=
    (∀ e, z e ≤ 1) ∧ ∃ x : E → ℚ, (∀ e, x e ≤ z e) ∧ lift a g es depth g.free x
def costs : Set ℚ := {v | ∃ z, projection a g es z ∧ g.value z = v}
def cutCosts : Set ℚ := {v | ∃ z, g.Covers ∅ z ∧ g.value z = v}

variable {a g es}
theorem supports {n : ℕ} {P : Finset E} {x : E → ℚ} (hz : lift a g es n P x) :
    g.Supports P x := by
  cases n with
  | zero => exact hz
  | succ n => exact hz.1

omit [DecidableEq E] [Fintype D] [Fintype V] [DecidableEq V] in
theorem monotone {x z : E → ℚ} (he : ∀ e, x e ≤ z e) : g.value x ≤ g.value z :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (g.nn i)

omit [DecidableEq E] [Fintype D] [Fintype V] [DecidableEq V] in
theorem value_nn {x : E → ℚ} (hx : ∀ e, 0 ≤ x e) : 0 ≤ g.value x :=
  sum_nonneg fun i _ => mul_nonneg (g.nn i) (hx _)

omit [Fintype E] in
theorem true_mono {A B : Finset E} (h : A ⊆ B) (e : E) :
    Net.paidBits A e ≤ Net.paidBits B e := by
  by_cases he : e ∈ A
  · simp [Net.paidBits,he,h he]
  · unfold Net.paidBits
    rw [ite_eq_right he]
    split <;> norm_num

theorem int_lift (_hg : g.possible) (_hall : ∀ e, e ∈ es) (ha : Front.Valid a g es)
    (n : ℕ) {P F : Finset E} (hf : g.Minimal P F) :
    lift a g es n P (Net.paidBits F) := by
  induction n generalizing P F with
  | zero => exact g.integral_flow hf
  | succ n ih =>
    let h := g.ordinary es P
    have hfee := (ha.compare P F hf).some
    let W := hfee.w
    have hw : (a P).PublicRows g (g.ordinaryY es P) (g.value (Net.paidBits F)) (y g es P) W := by
      rw [g.value_true]
      exact hfee.publicRow
    refine ⟨g.integral_flow hf,W,hw,?_⟩
    intro i
    have hb := Market.billable_cert (ha.pricing P) i
    obtain ⟨H,hsub,hc,hpay⟩ := hfee.subtract _ hb (.inr ⟨i,rfl⟩)
    obtain ⟨R,hR,hr⟩ := g.residual_minimal hc
    refine ⟨Net.paidBits R,true_mono (hR.trans (hsub.trans sdiff_subset)),?_,ih hr⟩
    rw [g.value_true,g.value_true]
    exact (add_le_add_left (g.bill_mono hR) _).trans hpay

theorem all_integers (hall : ∀ e, e ∈ es) (ha : Front.Valid a g es)
    {H : Finset E} (hf : g.serves H) : projection a g es (Net.paidBits H) := by
  have hg : g.possible := g.possible_iff.mpr ⟨H,hf⟩
  have hc : g.completes g.free H := g.lift_serves hf subset_union_right
  obtain ⟨F,hsub,hmin⟩ := g.residual_minimal hc
  refine ⟨?_,Net.paidBits F,true_mono hsub,int_lift hg hall ha _ hmin⟩
  intro i
  unfold Net.paidBits
  split <;> norm_num


/-- The reverse direction does not assume the existence of an optimal
integer decomposition of a fractional point. -/
theorem fractional (hg : g.possible) (hall : ∀ e, e ∈ es)
    (hl : ∀ P, (a P).Local g P (y g es P) (g.ordinaryY es P))
    {n : ℕ} {P : Finset E} {x : E → ℚ} (hx : lift a g es n P x) :
    (Front.deterministic a g es).admits g n P (g.value x) := by
  induction n generalizing P x with
  | zero =>
    have hc := g.flow_cut (supports hx)
    exact ⟨value_nn hc.nn,(g.ordinary_cut hg es hall hc).2⟩
  | succ n ih =>
    rw [lift] at hx
    obtain ⟨hf,w,hb,hnext⟩ := hx
    have ht := g.y_cover hg es hall (g.flow_cut hf)
    choose z hz using hnext
    rw [Program.admits]
    refine ⟨value_nn hf.nn,fun i => g.value (z i),?_,?_,?_⟩
    · exact (Front.slot_total g (a P) (y g es P)).le
    · exact hb.drift (g.ordinary_spec hg es hall P) (hl P) ht
        (fun i => g.value (z i)) (fun i => (hz i).2.1)
    · intro i
      exact ⟨monotone (hz i).1,ih (hz i).2.2⟩

omit [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem cut_below (g : Net V E D) : BddBelow (cutCosts g) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact value_nn hz.nn

theorem below (a : Front E D) (g : Net V E D) (es : List E) : BddBelow (costs a g es) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,⟨_,x,hx,h⟩,rfl⟩
  exact value_nn (fun i => ((supports h).nn i).trans (hx i))

theorem cut_to_root {x : E → ℚ} (hx : projection a g es x) :
    ∃ c ∈ cutCosts g, c ≤ g.value x := by
  obtain ⟨_,z,hsub,hz⟩ := hx
  obtain ⟨w,hc,hw⟩ := g.free_lift (g.flow_cut (supports hz))
  exact ⟨_,⟨w,hc,hw⟩,monotone hsub⟩

theorem all_points (hg : g.possible) (hall : ∀ e, e ∈ es) (ha : Front.Valid a g es) :
    ∃ H, (Front.deterministic a g es).solvesWith g es = some H ∧
      g.serves H ∧ g.forest H ∧ g.opt ∅ ∈ costs a g es ∧ g.opt ∅ ≤ g.bill H ∧
      ∀ c ∈ costs a g es, g.bill H ≤ (33567/20000)*c := by
  let A := Front.deterministic a g es
  obtain ⟨F,hF,he⟩ := g.optimal_minimal hg ∅
  have hserve : g.serves F := by simpa [Net.completes] using hF.serves
  have hu : g.opt ∅ ∈ costs a g es :=
    ⟨_,all_integers hall ha hserve,(g.value_true F).trans he⟩
  have h0 := Front.actual_lift a g es hg hall ha depth g.free
  have hw := Front.well a g es hg hall ha
  obtain ⟨H,ho,hc,hf,hl,_⟩ := A.same_output g es hall hg hw h0
  refine ⟨H,ho,hc,hf,hu,hl,?_⟩
  rintro _ ⟨x,⟨_,z,hsub,hz⟩,rfl⟩
  have hp := fractional hg hall ha.pricing hz
  obtain ⟨K,hk,_,_,_,hprice⟩ := A.same_output g es hall hg hw hp
  have heq : H = K := Option.some.inj (ho.symm.trans hk)
  rw [heq]
  exact hprice.trans (mul_le_mul_of_nonneg_left (monotone hsub) (by norm_num))

end
end R67.LP
