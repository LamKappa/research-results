import Candidate.Offline2087.RegionTree
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {b : Region C V} {g : Routes C V} {q : Post C V} {u : List Nat}
    {i j : C} {x y : V} {e : Edge V} {B K M N : Nat}

omit [DecidableEq V] in
theorem before_rank (w : Regular b.f) : i ∈ b.f.labels.take (rank b.f j) ↔ rank b.f i < rank b.f j := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨v,k,rfl⟩
    rw [rank,w.clean.idxOf_getElem];omega
  · intro v
    have n : rank b.f i < b.f.labels.length := List.idxOf_lt_length_of_mem (w.colors i)
    exact ⟨rank b.f i,by omega,List.getElem_idxOf n⟩

omit [DecidableEq V] in
theorem early_sum (a : b.Setup) (j : C) (g : C → Rat) :
    sumOn (b.f.labels.take (rank b.f j)) g =
      sumOn b.f.labels (fun i => if rank b.f i<rank b.f j then g i else 0) := by
  have p (l : List C) (nd : l.Nodup) :
      sumOn l g=sumOn b.f.labels (fun i => if i ∈ l then g i else 0) := by
    calc
      _ = sumOn l (fun v => sumOn b.f.labels (fun w => if v=w then g w else 0)) :=
        sumOn_congr _ (fun _ _ =>
          (Offline2087.Payment.sum_one a.regular.clean (a.regular.colors _) g).symm)
      _ = _ := by
        rw [commute l b.f.labels (fun v w => if v=w then g w else 0)]
        apply sumOn_congr;intro i _
        by_cases k : i∈l
        · rw [ite_eq_left k]
          apply Eq.trans _ (Offline2087.Payment.sum_one nd k (fun _ => g i))
          apply sumOn_congr;intro v _;grind
        · rw [ite_eq_right k]
          apply Eq.trans _ (all_zero l);apply sumOn_congr;intro v m;grind
  rw [p _ (a.regular.clean.sublist (List.take_sublist _ _))]
  apply sumOn_congr;intro i _
  simp only [before_rank (b:=b) a.regular]

variable (b u)
def weight (i : C) : Rat :=
  if b.live i then (((u[rank b.f i]?).getD 0:Nat):Rat) else 0
def volume := sumOn b.f.labels (b.weight u)
def scale := (b.volume u)⁻¹
omit [DecidableEq V] in
theorem weight_ok (i : C) : 0≤b.weight u i := by
  unfold weight;split <;> first | exact Rat.natCast_nonneg | exact Rat.le_refl
omit [DecidableEq V] in
theorem scale_ok : 0≤b.scale u := by
  have p : 0≤b.volume u := nn_sum (fun i _ => b.weight_ok u i)
  by_cases k : b.volume u=0
  · rw [scale,k,Rat.inv_zero];exact Rat.le_refl
  exact Rat.le_of_lt (Rat.inv_pos.mpr (by grind))

def normalized := pullMetric b.f.d b.project (b.scale u) (b.scale_ok u)
def allowed (i : C) (x : V) := b.live i && decide (rank b.f (b.first x)≤rank b.f i)
def bank : Color.System C V :=
  ⟨b.f.labels,b.origin,b.f.vs,b.center,b.ports,b.allowed,fare (b.normalized u),
    fun i => b.weight u i*b.scale u⟩
def town : Town C V := ⟨b.bank u,b.normalized u,b.D*b.scale u,b.marks,b.anchor,b.first,b.tree⟩
def vector (g : Routes C V) :=
  b.f.labels.map (fun i => (price b.f g i).floor.toNat)

variable {b u}

omit [DecidableEq V] in
theorem Setup.schedule (a : b.Setup) (p : 0<b.volume u) : (b.bank u).Schedule := by
  refine ⟨⟨a.regular.colors,a.regular.clean,a.regular.pts,a.regular.nd,
    List.mem_append_left _ a.portal⟩,fun i => Rat.mul_nonneg (b.weight_ok _ i) (b.scale_ok _),?_⟩
  change sumOn b.f.labels (fun i => b.weight u i * b.scale u)=1
  rw [sum_scale]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt p)

omit [DecidableEq V] in
theorem Setup.origin (a : b.Setup) (u : List Nat) : (b.bank u).moment (b.bank u).seed=0 := by
  apply Eq.trans _ (all_zero (b.f.labels.take (rank b.f b.origin)))
  apply sumOn_congr
  intro i m
  have t := (before_rank (b:=b) a.regular).mp m
  have k : ¬b.live i=true := fun e => Nat.not_le.mpr t (a.initial e)
  change b.weight u i*b.scale u=0
  rw [weight,ite_eq_right k,Rat.zero_mul]

theorem Setup.ready (a : b.Setup) (p : 0<b.volume u) : (b.town u).Ready := by
  refine ⟨a.schedule p,a.start,a.origin u,fun _ k => anchor_mem k,
    fun i => b.holds i,a.first,?_,rfl,?_,a.bridge,a.all⟩
  · intro i x t;change b.allowed i x=true at t
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at t
    exact t.2
  · intro x y
    have t := a.diameter x y
    change b.f.d.d (b.project x) (b.project y)*1 ≤ b.D at t
    rw [Rat.mul_one] at t
    exact Rat.mul_le_mul_of_nonneg_right t (b.scale_ok u)
end Offline2087.Blocks.Region
