import RP.SF165.Rate.Graph.Weighted
import RP.SF165.Rate.Graph.JointRank

/-! Merge by the protected quotient W before choosing a simultaneous
extension. The chosen representative has the best available share within
its class, and the threshold order uses the entire class weight. -/
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M I : Type} [AddCommGroup M] [Module Bit M]
  [DecidableEq E] [Fintype E] {v : E → M} {h : E}
  {D : Finset I} {u : I → M} {w : I → ℚ} {m : I → ℕ} {W : Submodule Bit M}

theorem merge_classes (d : E) (P : E → Prop) (n : E → ℕ)
    (ha : ∀ i ∈ D, ∃ e,P e ∧ W.mkQ (u i)=W.mkQ (v e) ∧ m i ≤ n e) :
    ∃ r : I → E, (∀ i ∈ D,W.mkQ (u i)=W.mkQ (v (r i))) ∧
      (∀ i ∈ D,m i ≤ n (r i)) ∧
      (∀ e ∈ D.image r,P e) ∧ Set.InjOn (W.mkQ ∘ v) (D.image r) := by
  let U := fun x => univ.filter (fun e => P e ∧ x=W.mkQ (v e))
  have choose (x) : ∃ e : E,(U x).Nonempty →
      e ∈ U x ∧ ∀ i ∈ U x,n i ≤ n e := by
    by_cases h : (U x).Nonempty
    · obtain ⟨e,he,hg⟩ := (U x).exists_max_image n h
      exact ⟨e,fun _ => ⟨he,hg⟩⟩
    exact ⟨d,fun g => (h g).elim⟩
  choose take ht using choose
  let r := fun i => take (W.mkQ (u i))
  have s (i) (hi : i ∈ D) : P (r i) ∧ W.mkQ (u i) = W.mkQ (v (r i)) ∧ m i ≤ n (r i) := by
    obtain ⟨e,he,hq,hm⟩ := ha i hi
    have hu : e ∈ U (W.mkQ (u i)) := mem_filter.mpr ⟨mem_univ _,he,hq⟩
    obtain ⟨hx,hy⟩ := ht _ ⟨_,hu⟩
    obtain ⟨hp,hx⟩ := (mem_filter.mp hx).2
    exact ⟨hp,hx,hm.trans (hy _ hu)⟩
  refine ⟨r,fun _ hi => (s _ hi).2.1,fun _ hi => (s _ hi).2.2,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (s i hi).1
  intro e he f hf eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
  exact congrArg take ((s i hi).2.1.trans (eq.trans (s j hj).2.1.symm))

variable [FiniteDimensional Bit M] [DecidableEq V] {G : Ends V E}

theorem ordinary_claim (c : Code G v) (h : E) (hw : ∀ i ∈ D,0 ≤ w i)
    (ha : ∀ i ∈ D, ∃ e,v e ∉ whole v h ∧ W.mkQ (u i)=W.mkQ (v e) ∧ m i ≤ 1) :
    Claimable v (whole v h) W D u w m := by
  obtain ⟨r,hr,hm,hp,_⟩ := merge_classes h (fun e => v e ∉ whole v h) (fun _ => 1) ha
  refine class_purchase u w m (fun _ => 1) r hw hr hm ?_
  intro B hb
  rw [sum_const,smul_eq_mul,mul_one]
  exact four_ports c h fun _ he => hp _ (hb he)

theorem combined_claim [Fintype V] (c : Code G v) (h : E) (hw : ∀ i ∈ D,0 ≤ w i)
    (hh : v h ∈ W) (p : Selection G h) (hp : ∀ Z : Zone G h,Z.Order (p Z))
    (ha : ∀ i ∈ D, ∃ e,(v e ∉ whole v h ∧ Admissible G h v W p e) ∧
      W.mkQ (u i)=W.mkQ (v e) ∧ m i ≤ shares G h e) :
    Claimable v (whole v h) W D u w m := by
  obtain ⟨r,hr,hm,he,hd⟩ := merge_classes h
    (fun e => v e ∉ whole v h ∧ Admissible G h v W p e) (shares G h) ha
  refine class_purchase u w m (shares G h) r hw hr hm ?_
  intro B hb
  exact joint_rank c hh hp (fun _ hx => (he _ (hb hx)).1)
    (fun _ h₁ _ h₂ h₃ => hd (hb h₁) (hb h₂) h₃)
    (fun _ hx => (he _ (hb hx)).2)

end
end R65.Rate.Graph
