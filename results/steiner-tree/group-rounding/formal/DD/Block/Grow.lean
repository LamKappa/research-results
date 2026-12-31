import DD.Block.Regular
import DD.Block.Fee
import DD.Weave.Blanket
import DD.Block.Buffer
namespace DD.Block
open KSum Early Twig Weave Budget Tile
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {c : Site V} {p R w L : ℝ} {n : Note} {t : BTree V} {z : V}

/-- Different prices for the two children but one threshold throughout. -/
theorem transition (A : World V ι) (p : ℝ) (c : Site V) (L : ℝ) (n i j : Note) :
    gap A p (outer c) L n = gap A p (leftHand c) c.right i + gap A p (rightHand c) c.left j +
      unroll A p c L n i j - penny*c.w := by
  simp only [gap,Branch.cost,outer,leftHand,rightHand,unroll,Site.tree,BTree.cost,decideAt];ring

theorem scales (h : c.OK A) :
    (leftHand c).length = c.left ∧ (rightHand c).length = c.right ∧
    (outer c).length = c.w+c.left := ⟨rfl,rfl,congrArg (c.w+·) h.sort⟩

namespace Normal
variable (k : Normal A p c z t w n)
include k

theorem fee : reward A (outer c) ⟨t,w⟩ = noiseFee A p c t w := by
  rw [noiseFee,ite_eq_left (beq_iff_eq.mpr k.layer),reward,bits,windowPay,windowWidth,Site.noise,k.stem]
  have me : (outer c).v = c.first := k.wire.head.rep
  have he : (Branch.mk t w).v = c.second := by rw [Site.second,k.shape_eq.2.1];rfl
  rw [me,he];rfl

theorem goes (M : Tile.Nominal) (m : InBand p) (u : Legal A p c.tree c.w L n) :
    let a := unaryCase A p c t w n
    let j := descend a t w (mate c)
    Legal A p t w c.left j ∧
      gap A p ⟨t,w⟩ c.left j + reward A (outer c) ⟨t,w⟩ - penny*(outer c).length ≤
        gap A p (outer c) L n := by
  intro a j
  have r := k.wire
  have prop : mate c = c.left := by
    rcases r.shape.2.2.1 with e|e
    · exact False.elim (k.close.2.2.1.ne e.symm)
    · exact e
  have note : Legal A p t w (mate c) j := r.child_note p n
  rw [prop] at note
  refine ⟨note,?_⟩
  let b := ray c t w n
  have low : 0 ≤ a.shapeError b := by
    rw [Job.shapeError];split
    · positivity
    · exact (r.geom n).y0
  have h : Price.margin * a.shapeError b + (mate c-c.left)/20 + noiseFee A p c t w +
      9/10000*over c.left c.w ≤ unroll A p c L n (innerNote c.i j) (innerNote c.j j) :=
    r.one_step M m u
  have kn : innerNote c.j j = j := by
    rw [innerNote,k.shape_eq.2.1,ite_eq_left ((Late.inner_iff _).mpr r.inner)]
  have inL : innerNote c.i j = zero := by rw [k.shape_eq.1];rfl
  have cost : gap A p (leftHand c) c.right zero = -penny*c.left := by
    have hl : c.left = c.a := by simp [Site.left,k.shape_eq.1,BTree.near]
    rw [leftHand,k.shape_eq.1,hl,leaf_gap _ _ _ _ _ _ r.head.part.legal.2.1]
  have q : rightHand c = ⟨t,w⟩ := by rw [rightHand,k.shape_eq.2.1,k.shape_eq.2.2]
  rw [prop,kn,inL] at h
  rw [transition _ _ _ _ _ zero j,k.fee,q,cost,(scales r.head).2.2]
  have h0 := mul_nonneg (by norm_num [Price.margin] : 0 ≤ Price.margin) low
  linarith only [h,h0,over0 c.left c.w]
end Normal

theorem directed (q : Weave.Wire A c z t w) (m : InBand p) (M : Tile.Nominal)
    (u : Legal A p c.tree c.w L n) (wide : ¬Thin A p c t w n) :
    ∃ i j, Legal A p c.i c.a c.right i ∧ Legal A p c.j c.b c.left j ∧
      30*penny*c.left+30*penny*c.right+penny*c.w ≤ unroll A p c L n i j := by
  let k := descend (unaryCase A p c t w n) t w (mate c)
  obtain ⟨l,r,_⟩ := q.twoNotes p k (q.child_note p n)
  refine ⟨_,_,l,r,?_⟩
  have b := q.one_step M m u
  have nl := noise_pos q p
  have cash := mul_le_mul_of_nonneg_left (le_of_not_gt wide)
    (by norm_num [Price.margin] : 0 ≤ Price.margin)
  have v := extra_slice q.head
  have g : c.w ≤ c.left+over c.left c.w := by
    linarith only [v.1,(show c.z ≤ c.left from min_le_right ..)]
  have key := dominant q.head.x0 (show c.left ≤ Late.near t w from q.close)
    (sub_nonneg.mpr q.shape.1) (over0 c.left c.w) g
  have e : Late.near t w+(mate c-c.left) = c.right := by linarith [q.real_sum]
  rw [e] at key
  linarith only [key,cash,nl,b]

theorem parallel (q : Weave.Twins A c) (m : InBand p) (M : Tile.Nominal)
    (u : Legal A p c.tree c.w L n) :
    ∃ i j, Legal A p c.i c.a c.right i ∧ Legal A p c.j c.b c.left j ∧
      30*penny*c.left+30*penny*c.right+penny*c.w ≤ unroll A p c L n i j := by
  obtain ⟨l,r,s⟩ := q.proved M m u
  refine ⟨_,_,l,r,?_⟩
  have g : c.w ≤ c.left+over c.left c.w := by
    linarith only [(extra_slice q.head).1,(show c.z ≤ c.left from min_le_right ..)]
  have h := dominant q.head.x0 q.head.xy (le_refl 0) (over0 c.left c.w) g
  have v := mul_nonneg (by norm_num [Price.margin] : 0 ≤ Price.margin) q.head.y0
  linarith only [h,v,s]
end
end DD.Block
