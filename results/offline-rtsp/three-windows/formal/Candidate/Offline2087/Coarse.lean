import Candidate.Offline2087.RegionDirect
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {b : Region C V} {g : Routes C V} {q : Post C V} {u : List Nat}
    {i j : C} {x y : V} {e : Edge V} {B K M N : Nat}
variable (b)
def late := cheapest (fun i => -(rank b.f i:Rat)) b.pin.1 (b.f.labels.filter b.live)
def start := b.anchor b.late
def forest := spanning b.f.vs b.start (fare b.metric)
def doubled (i : C) : Graph V := if b.late=i then b.forest++b.forest else []
def crude (q : Post C V) := b.finish q (mapRide b.project b.doubled)
variable {b}

omit [DecidableEq V] in
theorem Setup.latest (a : b.Setup) :
    b.live b.late=true ∧ ∀ j, b.live j=true → rank b.f j≤rank b.f b.late := by
  have m : b.late ∈ b.pin.1::(b.f.labels.filter b.live) := cheapest_mem ..
  constructor
  · rcases List.mem_cons.mp m with e|h
    · rw [e];exact real_active a.pivot
    · exact (List.mem_filter.mp h).2
  · intro j h
    have q : -(rank b.f b.late:Rat)≤ -(rank b.f j:Rat) :=
      cheapest_le (fun i => -(rank b.f i:Rat)) b.pin.1 _
        (.tail _ (List.mem_filter.mpr ⟨a.regular.colors j,h⟩))
    exact Rat.natCast_le_natCast.mp (by grind)

omit [DecidableEq V] in
theorem Setup.atStart (a : b.Setup) : b.start ∈ b.marks b.late := anchor_mem a.latest.1

theorem Setup.support (a : b.Setup) :
    Local b.f.vs b.forest ∧ Covers b.f.vs [b.start] b.forest := by
  have k := spanning_valid a.regular.nd (a.regular.pts b.start) (fare b.metric)
  exact ⟨k.1,k.2.1⟩

theorem Setup.isFull (a : b.Setup) : b.More b.doubled := by
  have first : Quota.attached (b.marks b.late) b.forest := by
    intro S r c e m
    have q := a.support.2 S (fun v k => by rw [List.mem_singleton.mp k];exact r b.start a.atStart) c
    exact ⟨q _ (a.regular.pts _),q _ (a.regular.pts _)⟩
  refine ⟨?_,?_,?_⟩
  · intro i;unfold doubled;split
    · next k => subst i;exact pack_double first
    · exact ⟨fun _ => rfl,fun _ _ _ _ k => False.elim (by contradiction)⟩
  · intro i m
    have t : b.late≠i := by intro e;rw [←e,a.latest.1] at m;contradiction
    exact ite_eq_right t
  · intro x _
    refine ⟨b.late,a.latest.2 _ (a.first x),?_⟩
    by_cases k : x=b.start
    · exact List.mem_append_left _ (k.symm ▸ a.atStart)
    apply List.mem_append_right
    rw [doubled,ite_eq_left rfl]
    apply vertices_monotone (l:=b.forest) (List.subset_append_left ..)
    by_cases e : x ∈ vertices b.forest
    · exact e
    have u : ConstantOn (fun v => decide (v≠x)) b.forest := by
      intro i h
      have p : i.1≠x := fun q => e (q ▸ (endpoints _ i h).1)
      have r : i.2≠x := fun q => e (q ▸ (endpoints _ i h).2)
      exact (decide_eq_true p).trans (decide_eq_true r).symm
    have v := a.support.2 _ (fun v m => by rw [List.mem_singleton.mp m];exact decide_eq_true (Ne.symm k))
      u x (a.regular.pts _)
    simp at v

def combined (b : Region C V) (g : Routes C V) := g.map Prod.snd ++ b.tree

namespace Given
variable (h : b.Given g N M B)
include h
theorem coverage : Covers b.f.vs [b.start] (b.combined g) := by
  intro S k c
  have t : ConstantOn S b.tree := fun e m => c e (List.mem_append_right _ m)
  have r : S b.start=true := k _ (.head _)
  have start := b.holds _ h.setup.atStart
  have center : S b.center=true := by
    cases q : S b.center with
    | true => rfl
    | false =>
      have u := h.setup.bridge (fun v => !(S v)) (fun x p => by
        rw [List.mem_singleton.mp p,q];rfl) (fun e m => by dsimp only;rw [t _ m]) b.start start
      rw [r] at u;contradiction
  have all := h.setup.bridge S (fun _ m => by rw [List.mem_singleton.mp m];exact center) t
  intro x _
  obtain ⟨i,_,_,p⟩ := h.earliest x
  rcases List.mem_append.mp p with u|u
  · exact all _ (b.holds _ u)
  · exact constant_of_attached (h.legal.connected i) (fun v t => all v
      (List.mem_append_left _ (real_port t)))
      (fun e m => c _ (List.mem_append_left _ (List.mem_map.mpr ⟨(i,e),painted.mp m,rfl⟩))) x u

theorem price0 : sumOn b.forest (fare b.metric) ≤ Blocks.total b.f g+b.P := by
  have a : Local b.f.vs (b.combined g) := fun _ _ => ⟨h.grid.pts _,h.grid.pts _⟩
  have t := Tree.minimal a h.coverage (r:=b.start) (.head _) (fun _ _ => h.grid.pts _)
    h.grid.nd (fare b.metric) (fun _ _ => b.metric.pos ..)
  have q : mapGraph b.project (g.map Prod.snd)=g.map Prod.snd := by
    apply identity_edges (xs:=b.points)
    · intro v m;exact ite_eq_left ((in_land h.grid.toRegular).mp m)
    intro e k;obtain ⟨w,m,rfl⟩ := List.mem_map.mp k
    exact ⟨(in_land h.grid.toRegular).mpr (h.legal.roads _ m).1,
      (in_land h.grid.toRegular).mpr (h.legal.roads _ m).2⟩
  apply Rat.le_trans t
  rw [combined,sum_append,metric,cost_map,q,sum_map,h.setup.tree_price,Rat.mul_one,Rat.mul_one]
  exact Rat.le_refl

theorem uniform (i : C) :
    b.raw (mapRide b.project b.doubled) i≤2*(Blocks.total b.f g+b.P) := by
  have r : sumOn (mapGraph b.project (b.forest++b.forest)) (fare b.f.d) =
      2*sumOn b.forest (fare b.metric) := by
    have k := cost_map b.f.d b.project (b.forest++b.forest) (show (0:Rat)≤1 by decide)
    rw [Rat.mul_one] at k
    rw [←k,sum_append]
    unfold metric;grind
  have p := h.price0
  rw [raw]
  have u := Offline2087.Payment.sum_one h.grid.clean (h.grid.colors b.late)
    (fun _ => 2*(Blocks.total b.f g+b.P))
  apply Rat.le_trans _ (by rw [u];exact Rat.le_refl :
    sumOn b.f.labels (fun j => if b.late=j then 2*(Blocks.total b.f g+b.P) else 0)≤_)
  apply sumOn_mono;intro j _
  have n : 0≤Blocks.total b.f g := amount_nn ..
  have d := b.posP
  rw [mapRide,doubled]
  split <;> split
  all_goals first | rw [r];grind | change (0:Rat)≤_;grind | grind

theorem crude (top : (M:Rat)≤bucket) (price : b.P≤2*Blocks.total b.f g) :
    Fits b.f b.area b.p g (b.crude (target b.f g)) ∧
      Attains b.f g (b.crude (target b.f g)) Blocks.initial := by
  apply h.simulate h.setup.isFull
  intro i
  have a := h.uniform i
  have c := Rat.le_trans (Rat.natCast_le_natCast.mpr h.grid.bands) top
  have n : 0≤Blocks.total b.f g := amount_nn ..
  have d := b.posP
  have t := Rat.mul_le_mul_of_nonneg_right c d
  have r := suffix_nn b.f g i
  unfold Blocks.initial spentBefore
  unfold bucket at *
  grind
end Given
end Offline2087.Blocks.Region
