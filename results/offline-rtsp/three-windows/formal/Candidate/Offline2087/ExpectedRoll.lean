import Candidate.Offline2087.GhostCharge
import Candidate.Offline2087.Triangle
namespace Offline2087.Roll
open OnlineRTSP OnlineRTSP.Network Quota Color Channel Circle Island
variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {r : Roll C V} {t : Cell} {i : C} {x : V} {e : Edge V}
    {g : Paint C V} {claim : V → C} {l : C → List V}


def law {r : Roll C V} (h : r.Long) := Circle.random r.h h.pos r.mesh

theorem Long.delay (h : r.Long) (i : C) : 0≤r.delay i ∧ r.delay i≤r.h := by
  have a := h.good.axis.unit i
  have := h.room;have := h.pos;unfold Roll.delay;grind

theorem Long.nonneg (h : r.Long) (i : C) : 0≤r.delay i/r.h := by
  apply Rat.le_of_mul_le_mul_right _ h.pos
  rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt h.pos)]
  exact (h.delay _).1

theorem Long.mean (h : r.Long) (i : C) (x : V) (n : r.central x=true) :
    (law h).avg (fun t => test (r.delay i) (atPhase r.h (Orbit.moment r.visits x) t)) =
      r.delay i/r.h := by
  have pos := h.orbit.range _ (h.whereAt n)
  apply Circle.uniform h.pos pos.1 pos.2 (h.delay i).1 (h.delay i).2
  exact cut_subset (List.mem_map.mpr ⟨_,h.whereAt n,rfl⟩)
    (List.mem_map.mpr ⟨i,h.good.axis.full _,rfl⟩)

theorem Base.gate (h : r.Base) (m : r.b.live i=true)
    (p : Comparison.gate r.home (r.b.marks i) x) (t : Cell) :
    (r.caseOf t).usable i x=true := by
  rcases p with e|v
  · rw [e];exact (h.recovery t).ready m (h.recovery t).anchor.2.2
  have u : (r.caseOf t).project x=x := ite_eq_left (h.contains i x v)
  rw [Recovery.usable_iff]
  refine ⟨i,h.good.axis.full i,m,Nat.le_refl _,?_⟩
  rw [u];exact List.mem_append_left _ v

theorem Long.edge (h : r.Long) (i : C) (a : r.b.live i=true)
    (b : r.central e.1=true) (c : r.central e.2=true) :
    (law h).avg (fun t => (r.caseOf t).fee i e)≤
      r.delay i/r.h*Comparison.offer r.home (r.b.marks i) r.b.d e := by
  let f := fun t => test (r.delay i) (atPhase r.h (Orbit.moment r.visits e.2) t)
  let w := Comparison.offer r.home (r.b.marks i) r.b.d e
  have cap : 0≤w := Comparison.nn_offer ..
  have exp : (law h).avg (fun t => f t*w)=r.delay i/r.h*w :=
    ((law h).scale f w).trans (congrArg (·*w) (h.mean i _ c))
  change _ ≤ r.delay i/r.h*w
  rw [←exp]
  apply Mix.mono
  intro t p
  have paid : (r.caseOf t).cost e=fare r.b.d e := by
    have a₁ : (r.caseOf t).project e.1=e.1 := ite_eq_left b
    have a₂ : (r.caseOf t).project e.2=e.2 := ite_eq_left c
    rw [Recovery.cost,Recovery.arc,a₁,a₂];rfl
  have k := h.actual (i:=i) (x:=e.2) p c a
  have skip := h.toBase.gate (x:=e.2) a
  unfold Recovery.fee
  rw [paid]
  unfold f test
  by_cases live : (r.caseOf t).usable i e.2=true
  · rw [ite_eq_left live];split <;> grind
  have z : atPhase r.h (Orbit.moment r.visits e.2) t<r.delay i := by grind
  have w₀ : w=fare r.b.d e := ite_eq_right (fun q => live (skip q.2 t))
  rw [ite_eq_right live,ite_eq_left z,Rat.one_mul,w₀]
  exact Rat.le_refl

theorem Long.column (h : r.Long) (v : Charges r l claim) (i : C) :
    (law h).avg (fun t => sumOn (Paint.closed r.home (r.travel l i)) ((r.caseOf t).fee i)) ≤
      r.delay i/r.h*r.b.sys.budget i := by
  rw [(law h).agree (fun t _ => stripped h.toBase l t i)]
  have n := h.nonneg i
  by_cases a : r.b.live i=true
  · apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (v.pays i) n)
    rw [Mix.sum,←sum_left]
    apply sumOn_mono;intro e m
    let xs := r.home::l i
    have p : Local xs (Paint.closed r.home (l i)) := by
      apply moves_local (.head _)
      intro x k
      rcases List.mem_append.mp k with k|k
      · exact .tail _ k
      · rw [List.mem_singleton.mp k];exact .head _
    exact h.edge i a (v.center i _ (p e m).1) (v.center i _ (p e m).2)
  · have u : l i=[] := v.asleep i (by grind)
    have z (t : Cell) : sumOn (Paint.closed r.home (l i)) ((r.caseOf t).fee i)=0 := by
      rw [u]
      change (r.caseOf t).fee i (r.home,r.home)+0=0
      have k : (r.caseOf t).project r.home=r.home := (h.recovery t).anchor.2.2
      rw [hide_cost k k,Rat.add_zero]
    rw [(law h).agree (fun t _ => z t),Mix.const]
    exact Rat.mul_nonneg n (h.good.schedule.funded _)

theorem Long.average (h : r.Long) (v : Charges r l claim) :
    (law h).avg (fun t => sumOn r.b.axis.labels
      (fun i => sumOn (Paint.closed r.home (r.travel l i)) ((r.caseOf t).fee i))) ≤ r.limit := by
  rw [Mix.sum]
  apply Rat.le_trans (sumOn_mono _ (fun i _ => h.column v i))
  have x : 0<2*r.h := by have := h.pos;grind
  apply Rat.le_of_mul_le_mul_right _ x
  rw [limit,Rat.div_mul_cancel (Rat.ne_of_gt x)]
  have y := h.good.schedule.triangle h.time (Rat.le_of_lt h.modest)
  have eq : (sumOn r.b.axis.labels (fun i => r.delay i/r.h*r.b.sys.budget i))*(2*r.h)=
      2*sumOn r.b.axis.labels (fun i => r.delay i*r.b.sys.budget i) := by
    rw [←sum_scale,←sum_left]
    apply sumOn_congr;intro i _
    have := Rat.div_mul_cancel (a:=r.delay i) (Rat.ne_of_gt h.pos)
    grind
  rw [eq]
  exact y

end Offline2087.Roll
