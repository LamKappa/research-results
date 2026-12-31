import RP.SF165.Rate.Graph.Claims
import RP.SF165.Rate.Graph.DualCost
import RP.SF165.Rate.Graph.Tariffs

/-! One-bit and both multi-bit aggregate bounds follow from the same
ceiling for actual demand measurements. The public fee on a chosen row
is collected once. The unused cost on a real edge is collected once. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {V X E D : Type} [DecidableEq X] [DecidableEq D] [Fintype D] [DecidableEq E]
  {F A P : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {G : Ends X ↥A} {h : ↥A} {g : Net V E D}
  {B I : Finset (Mask D)} {fee : Mask D → ℚ} {w : E → ℚ} {L : ℚ}
  {W : Submodule Bit (Mask D)} {m : Mask D → ℕ}

theorem View.collect_income (a : View F s R r A G h) (hr : g.Routing P F s)
    (hw : Protected (labels R s A) h W)
    (hh : W ≤ baseSpace R (inner R W I)) (hq : faithful (clip R) (rows id I))
    (he : ∀ e ∈ F,0 ≤ w e) (hc : Ceiling F s R I fee w L)
    (ha : Claimable (labels R s A) (whole (labels R s A) h) W
      (demand R W I m) (clip R) fee (m ∘ clip R)) :
    (∑ i ∈ inner R W I,fee i)+(∑ e ∈ F,w e*down (labels R s A) h W (clip R (s e)))+
      (∑ i ∈ I \ inner R W I,(m (clip R i):ℚ)/4*fee i) ≤ L := by
  obtain ⟨S,hs,q,hq',hp⟩ := a.collect_inner hr hw hh hq ha
  rw [add_right_comm]
  exact le_trans (add_le_add hp le_rfl) (hq'.income he hc hs)

theorem View.protected_ordinary (a : View F s R r A G h) (hr : g.Routing P F s)
    (hp : Protected (labels R s A) h W)
    (hh : W ≤ baseSpace R (inner R W I)) (hq : faithful (clip R) (rows id I))
    (hf : ∀ i ∈ I,0 ≤ fee i) (hw : ∀ e ∈ F,0 ≤ w e)
    (hc : Ceiling F s R I fee w L) :
    (∑ i ∈ inner R W I,fee i)+(∑ e ∈ F,w e*down (labels R s A) h W (clip R (s e)))+
      (∑ i ∈ I \ inner R W I,ordinaryExtra (labels R s A) h W (clip R i)*fee i) ≤ L := by
  apply a.collect_income hr hp hh hq hw hc (m:=ordinaryUnits (labels R s A) h W)
  apply ordinary_claim a.code h
  · exact fun i hi => hf _ (mem_sdiff.mp (mem_filter.mp hi).1).1
  exact fun i hi => ordinary_pos (mem_filter.mp hi).2

theorem View.protected_joint [Fintype X] (a : View F s R r A G h) (hr : g.Routing P F s)
    (hb : Protected (labels R s A) h W)
    (hh : W ≤ baseSpace R (inner R W I)) (hq : faithful (clip R) (rows id I))
    (hf : ∀ i ∈ I,0 ≤ fee i) (hw : ∀ e ∈ F,0 ≤ w e)
    (hc : Ceiling F s R I fee w L) (p : Selection G h) (hp : ∀ Z : Zone G h,Z.Order (p Z)) :
    (∑ i ∈ inner R W I,fee i)+(∑ e ∈ F,w e*down (labels R s A) h W (clip R (s e)))+
      (∑ i ∈ I \ inner R W I,jointExtra G (labels R s A) h W p (clip R i)*fee i) ≤ L := by
  apply a.collect_income hr hb hh hq hw hc (m:=jointUnits G (labels R s A) h W p)
  exact combined_claim a.code h (fun i hi => hf _ (mem_sdiff.mp (mem_filter.mp hi).1).1)
    hb.root p hp (fun _ hi => a.code.joint_pos (mem_filter.mp hi).2)

theorem View.ordinary_income (a : View F s R r A G h) (hr : g.Routing P F s)
    (hb : Base (labels R s A) R h B) (hs : B ⊆ I) (hq : faithful (clip R) (rows id I))
    (hf : ∀ i ∈ I,0 ≤ fee i) (hw : ∀ e ∈ F,0 ≤ w e)
    (hc : Ceiling F s R I fee w L) :
    (∑ i ∈ inner R (baseSpace R B) I,fee i)+
      (∑ e ∈ F,w e*down (labels R s A) h (baseSpace R B) (clip R (s e)))+
      (∑ i ∈ I \ inner R (baseSpace R B) I,
        ordinaryExtra (labels R s A) h (baseSpace R B) (clip R i)*fee i) ≤ L :=
  a.protected_ordinary hr hb.protected (inner_eq R hs).ge hq hf hw hc

theorem View.joint_income [Fintype X] (a : View F s R r A G h) (hr : g.Routing P F s)
    (hb : Base (labels R s A) R h B) (hs : B ⊆ I) (hq : faithful (clip R) (rows id I))
    (hf : ∀ i ∈ I,0 ≤ fee i) (hw : ∀ e ∈ F,0 ≤ w e)
    (hc : Ceiling F s R I fee w L) (p : Selection G h) (hp : ∀ Z : Zone G h,Z.Order (p Z)) :
    (∑ i ∈ inner R (baseSpace R B) I,fee i)+
      (∑ e ∈ F,w e*down (labels R s A) h (baseSpace R B) (clip R (s e)))+
      (∑ i ∈ I \ inner R (baseSpace R B) I,
        jointExtra G (labels R s A) h (baseSpace R B) p (clip R i)*fee i) ≤ L :=
  a.protected_joint hr hb.protected (inner_eq R hs).ge hq hf hw hc p hp

end
end R65.Rate.Graph
