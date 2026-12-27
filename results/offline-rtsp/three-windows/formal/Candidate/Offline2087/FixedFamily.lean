import Candidate.Offline2087.PriceMass
import Candidate.Offline2087.ConvexJoin

/-! Give the elements of every rational convex combination a common
finite set of names. Coincident endpoint pairs still have distinct
edge names. -/
namespace Offline2087.Dominance
open OnlineRTSP OnlineRTSP.Network
variable {V E : Type} {p : Join.Instance V E} {l : List E}

structure Family (p : Join.Instance V E) (l : List E) where
  items : List (Join.Mask E)
  nd : items.Nodup
  valid : ∀ f∈items, Join.Solves p l f
  name : Join.Mask E → Join.Mask E
  included : ∀ f, Join.Solves p l f → name f∈items
  agree : ∀ f, ∀ i∈l, name f i=f i

theorem common_family [DecidableEq E] (p : Join.Instance V E) (l : List E) :
    Nonempty (Family p l) := by
  classical
  obtain ⟨K,h,s⟩ := Distribution.unique_keys (Join.allMasks l)
  let a (f : Join.Mask E) := Classical.choose (Join.masks_total l f)
  have z (f : Join.Mask E) : a f∈Join.allMasks l ∧ ∀ e∈l, a f e=f e :=
    Classical.choose_spec (Join.masks_total l f)
  refine ⟨⟨K.filter (fun f => decide (Join.Solves p l f)),h.filter _,
    fun _ v => of_decide_eq_true (List.mem_filter.mp v).2,a,?_,fun f => (z f).2⟩⟩
  intro f ok
  apply List.mem_filter.mpr
  refine ⟨s (z f).1,decide_eq_true ?_⟩
  intro c
  rw [←ok c]
  exact Join.toggle_agree (fun e m => by rw [(z f).2 e m])

def Probable (F : Family p l) (z : Point E) (w : Join.Mask E → Rat) :=
  (∀ m∈F.items, 0≤w m ∧ w m≤1) ∧ sumOn F.items w=1 ∧
    ∀ e∈l, sumOn F.items (fun m => if m e then w m else 0) ≤ z e
theorem fixed_rows {X : List (Join.Mask E × Rat)} {z : Point E} (F : Family p l)
    (v : Witness p l z X) : ∃ w, Probable F z w := by
  classical
  let w (a : Join.Mask E) := Distribution.mass X (fun f => decide (a ∈ [F.name f]))
  have pay (f : Join.Mask E → Rat) :
      sumOn X (fun q => q.2*f (F.name q.1))=sumOn F.items (fun a => w a*f a) := by
    have k := Distribution.score_keys X (fun t => [F.name t]) f F.nd
      (fun r m => ⟨by simp,fun a b => by
        obtain rfl := List.mem_singleton.mp b
        exact F.included _ (v.solves _ m).2⟩)
    have t (x : Join.Mask E) : sumOn [x] f=f x := Rat.add_zero _
    simpa only [Distribution.score,t] using k
  have nn (a : Join.Mask E) (_ : a∈F.items) : 0≤w a := by
    apply nn_sum;intro q m
    have b := (v.solves q m).1
    split <;> grind
  have u : sumOn F.items w=1 := by
    have t := pay (fun _ => 1)
    simp only [Rat.mul_one] at t
    exact t.symm.trans v.prob
  refine ⟨w,fun m b => ⟨nn m b,by rw [←u];exact Payment.member_le nn b⟩,u,?_⟩
  intro e a
  have t := pay (fun m => if m e then 1 else 0)
  calc
    _ = sumOn F.items (fun m => w m*(if m e then 1 else 0)) :=
      sumOn_congr _ (fun m _ => by split <;> grind)
    _ = _ := t.symm
    _ = combination X e := by
      apply sumOn_congr;intro q _
      rw [F.agree _ e a];split <;> grind
    _ ≤ z e := v.bound _ a
end Offline2087.Dominance
