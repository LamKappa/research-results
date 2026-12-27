import Candidate.Offline2087.Hull
import Candidate.IntegralJoin

/-! Appendix C. A cost theorem for every nonnegative price implies
a *single* rational convex combination dominated on every edge name. -/
namespace Offline2087.Dominance
open OnlineRTSP OnlineRTSP.Network
variable {V E : Type} {vs : List V} {l : List E} {p : Join.Instance V E}
def offset (z : Point E) (a : Join.Mask E) : Point E :=
  fun e => (if a e then 1 else 0) - z e
def combination (X : List (Join.Mask E × Rat)) (e : E) :=
  sumOn X (fun w => if w.1 e then w.2 else 0)
def share (X : List (Join.Mask E × Rat)) := sumOn X Prod.snd
structure Witness (p : Join.Instance V E) (l : List E) (z : Point E)
    (X : List (Join.Mask E × Rat)) : Prop where
  solves : ∀ t ∈ X, 0≤t.2 ∧ Join.Solves p l t.1
  prob : share X=1
  bound : ∀ e∈l, combination X e≤z e

def rescale (t : Rat) (X : List (Join.Mask E × Rat)) := X.map (fun v => (v.1,t*v.2))
theorem share_rescale (t : Rat) (X : List (Join.Mask E × Rat)) :
    share (rescale t X)=t*share X := by
  rw [share,rescale,sum_map];exact sum_left ..

theorem inc_rescale (t : Rat) (X : List (Join.Mask E × Rat)) (e : E) :
    combination (rescale t X) e=t*combination X e := by
  rw [combination,rescale,sum_map,combination,←sum_left]
  apply sumOn_congr;intro a m
  dsimp only;split <;> grind

theorem present {F : List (Join.Mask E)} (v : ∀ f∈F, Join.Solves p l f)
    {x z : Point E} (h : Hull (F.map (offset z)) x) :
    ∃ X : List (Join.Mask E × Rat),
      (∀ t∈X, 0≤t.2 ∧ Join.Solves p l t.1) ∧ share X=1 ∧
        ∀ e, combination X e=x e+z e := by
  induction h with
  | @single u m =>
    obtain ⟨a,k,rfl⟩ := List.mem_map.mp m
    refine ⟨[(a,1)],?_,Rat.add_zero _,?_⟩
    · intro t h;obtain rfl := List.mem_singleton.mp h;exact ⟨show (0:Rat)≤1 by decide,v _ k⟩
    · intro e
      change (if a e then (1:Rat) else 0)+0=_;unfold offset;grind
  | @average x y t _ _ n m a b =>
    obtain ⟨X,p₀,c,q⟩ := a
    obtain ⟨Y,p₁,d,u⟩ := b
    refine ⟨rescale t X++rescale (1-t) Y,?_,?_,?_⟩
    · intro v h
      rcases List.mem_append.mp h with v'|v'
      · obtain ⟨r,s,rfl⟩ := List.mem_map.mp v'
        exact ⟨Rat.mul_nonneg n (p₀ r s).1,(p₀ r s).2⟩
      · obtain ⟨r,s,rfl⟩ := List.mem_map.mp v'
        exact ⟨Rat.mul_nonneg (by grind) (p₁ r s).1,(p₁ r s).2⟩
    · change sumOn _ Prod.snd=_
      rw [sum_append]
      change share _+share _=1
      rw [share_rescale,share_rescale,c,d];grind
    · intro e
      rw [combination,sum_append]
      change combination _ e+combination _ e=_
      rw [inc_rescale,inc_rescale,q,u,mix];grind

theorem cost_offset (l : List E) (w z : Point E) (f : Join.Mask E) :
    product l w (offset z f)=Join.bill l f w - Join.weight l z w := by
  have calcAdd : product l w (offset z f)+Join.weight l z w=Join.bill l f w := by
    unfold product Join.weight Join.bill
    rw [←sumOn_add]
    apply sumOn_congr;intro i _
    unfold offset Join.chooseOn;split <;> grind
  grind

theorem dominated [DecidableEq V] [DecidableEq E] (all : ∀ v, v ∈ vs) (nd : vs.Nodup)
    (simple : l.Nodup) {z : Point E} (cuts : Join.Feasible p l z) :
    ∃ X, Witness p l z X := by
  classical
  let F := (Join.allMasks l).filter fun f => decide (Join.Solves p l f)
  have legal (f) (m : f∈F) : Join.Solves p l f := of_decide_eq_true (List.mem_filter.mp m).2
  have test : Possible l (F.map (offset z)) := by
    intro w n
    obtain ⟨f,r,v⟩ := Join.joins_below all nd simple cuts n
    obtain ⟨g,m,h⟩ := Join.masks_total l f
    have u : Join.Solves p l g := by
      intro c
      rw [←r c]
      exact Join.toggle_agree (fun i k => by rw [h i k])
    refine ⟨offset z g,List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,decide_eq_true u⟩,rfl⟩,?_⟩
    have same : Join.bill l g w=Join.bill l f w :=
      sumOn_congr _ (fun i k => by unfold Join.chooseOn;rw [h i k])
    rw [cost_offset,same];rw [Join.sum_mask] at v;grind
  obtain ⟨x,a,b⟩ := finite simple test
  obtain ⟨X,h,t,u⟩ := present legal a
  exact ⟨X,h,t,fun i m => by rw [u];have := b i m;grind⟩
end Offline2087.Dominance
