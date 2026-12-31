import DD.Early.Sole
import DD.Early.Residual
namespace DD.Early.Sole
open Finset KSum Twig Clock Budget Price
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c y : Site V} {u x : V} {a b l r : ℝ}
variable (s : Sole c u y.tree y.w) (e : y.Readout a l r x)
include s e

theorem pair_face (ok : c.OK A) (level : a ≤ c.d) {v : ℝ} (vl : l < v) (vr : v ≤ r) :
    c.opens v = clear {y.second,x} := by
  obtain ⟨h,hw⟩ := s.child ok
  have near := level.trans_eq (s.root_eq ok)
  have left : v ≤ slack y.tree y.w :=
    ((vr.trans e.floor).trans near).trans (min_le_right ..)
  have step := vl.trans_le vr
  funext S
  rw [s.open_eq ((vr.trans e.floor).trans level)]
  by_cases m : y.second ∈ S
  · have cl := locked h hw (show trigger y.tree ∈ S from m)
    rw [cl,ite_eq_right left.not_gt];simp [clear,m]
  · have eq : Y y.tree y.w S = y.after S :=
      low_branch h hw S (show hit y.tree S = 0 from ite_eq_right m)
    rw [eq]
    by_cases n : x ∈ S
    · rw [ite_eq_right (vr.trans (e.yes S step n)).not_gt];simp [clear,m,n]
    · rw [ite_eq_left ((e.no S step n).trans_lt vl)];simp [clear,m,n]

theorem extra4_ge (ok : c.OK A) :
    0 ≤ premium A c.first c.second (clear {y.second,x}) - c.common A := by
  have hh : ({y.second,x} : Finset V) ⊆ labels c.tree :=
    insert_subset_iff.mpr ⟨s.tr,singleton_subset_iff.mpr (s.sub e.mem)⟩
  exact sub_nonneg.mpr ((Event.clear hh).basic ok.part.sub
    (ok.part.substantial trivial).le c.both_full.1 c.both_full.2)

theorem both_bands (ok : c.OK A) (level : a ≤ c.d) :
    c.common A*c.z + c.threeExtra A y.second*windowWidth c y.tree y.w +
      (premium A c.first c.second (clear {y.second,x})-c.common A)*(r-l) ≤
      Budget.early (c.opening A) := by
  let q3 := c.threeExtra A y.second
  let q4 := premium A c.first c.second (clear {y.second,x})-c.common A
  let F := fun t => c.common A*upto c.z t + q3*slab y.U c.d t + q4*slab l r t
  have n : 0 ≤ q3 := ok.three_nn s.tr
  have m : 0 ≤ q4 := s.extra4_ge e ok
  have k : c.d ≤ c.z := min_le_right ..
  have er : r ≤ c.d := e.floor.trans level
  have ucap := e.cap
  have z : width F ≤ Budget.early (c.opening A) := by
    refine ok.open_lower ?_ ?_ ?_
    · intro t _
      have u (a b : ℝ) : 0 ≤ slab a b t := by unfold slab;split <;> norm_num
      exact add_nonneg (add_nonneg (mul_nonneg (Site.OK.base_nn ..) (upto_nonneg ..))
        (mul_nonneg n (u ..))) (mul_nonneg m (u ..))
    · intro v positive hz
      dsimp only [F];rw [upto,ite_eq_left hz,mul_one,slab,slab]
      by_cases test : y.U < v ∧ v ≤ c.d
      · have outside : ¬(l < v ∧ v ≤ r) := fun h => test.1.not_ge (h.2.trans ucap)
        rw [ite_eq_left test,ite_eq_right outside,mul_zero,add_zero,mul_one,
          Site.ticket,s.high_face ok test.1 test.2]
        exact ok.three_value s.tr
      · rw [ite_eq_right test,mul_zero,add_zero]
        split
        · rename_i vr
          rw [mul_one,Site.ticket,s.pair_face e ok level vr.1 vr.2]
          dsimp only [q4];exact le_of_eq (by ring)
        · rw [mul_zero,add_zero];exact ok.enough positive
    · intro t ht
      simp [F,upto,slab,ht.not_ge,(k.trans_lt ht).not_ge,((er.trans k).trans_lt ht).not_ge]
  have h0 : 0 ≤ y.U := le_max_left ..
  dsimp only [F] at z
  rw [Lin.add,Lin.add,Lin.mul,Lin.mul,Lin.mul,paid_upto ok.z0,clip_length h0,
    paid_slab e.ln e.order,s.root_eq ok] at z
  exact z

theorem boosted (ok : c.OK A) (h0 : a ≤ c.d) (hi : a ≤ b) (d : c.d ≤ b) :
    c.common A*c.z +
    A.slice c.tree*y.highPay a b + (1-A.slice c.tree)*windowPay A c y.tree y.w ≤
    Budget.early (c.opening A) + Budget.early (c.pressure A) + Budget.early (y.innerRed A) := by
  have yc : y.OK A := ⟨(s.child ok).1,(s.child ok).2⟩
  have m := e.high_paid yc hi
  have p := s.enroll ok d
  have q := s.both_bands e ok h0
  have full := (four_lower ok.part.sub (ok.part.substantial trivial).le
    c.both_full.1 c.both_full.2 (show y.second ∈ labels c.tree from s.tr) (s.sub e.mem)).1
  change c.common A + 1/10*A.slice c.tree ≤ premium A c.first c.second (clear {y.second,x}) +
    A.paidPair y.second x 0 at full
  have lo : max 0 (a-y.U) ≤ windowWidth c y.tree y.w := by
    rw [windowWidth,←s.root_eq ok];exact max_le_max le_rfl (sub_le_sub_right h0 _)
  have z : 0 ≤ E := (Price.early.1.trans (Price.early.2.1.trans Price.early.2.2.1)).le
  have keep : A.slice c.tree*(E*max 0 (y.V'-b)) ≤ E*max 0 (y.V'-b) :=
    mul_le_of_le_one_left (mul_nonneg z (le_max_left ..)) (θ_bounds _).2
  have k : A.slice c.tree*max 0 (a-y.U) ≤ A.slice c.tree*windowWidth c y.tree y.w :=
    mul_le_mul_of_nonneg_left lo (θ_bounds _).1
  have length := sub_nonneg.mpr e.order
  have f := mul_le_mul_of_nonneg_right full length
  rw [Site.threeExtra] at q
  rw [Site.highPay,←e.eq,windowPay]
  change _ + _ + _ * (1/100*c.noise A y.second*_ ) ≤ _
  linarith only [k,keep,f,m,p,q]

end
end DD.Early.Sole
