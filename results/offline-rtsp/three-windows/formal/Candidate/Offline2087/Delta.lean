import Candidate.Offline2087.Slice

/-! Cost-valued δ and φ. Keeping the factor c_e inside the weighted
sum also covers a zero-cost link without ever dividing by zero. -/
namespace Offline2087.Payment
open OnlineRTSP OnlineRTSP.Network Price

def delta (a : Law) (c : Rat) (D : Sample) (m : Rat) :=
  a.mean (fun s => toss m s*(c+D s))

theorem toss_range (x s : Rat) : 0 ≤ toss x s ∧ toss x s ≤ 1 := by unfold toss;split <;> grind
theorem toss_mono {x y : Rat} (h : x ≤ y) (s : Rat) : toss x s ≤ toss y s := by
  unfold toss;grind

theorem delta_mono (a : Law) {c x y : Rat} {D : Sample}
    (p : ∀ s, -c ≤ D s) (h : x≤y) : delta a c D x ≤ delta a c D y := by
  apply a.mono
  intro s
  exact Rat.mul_le_mul_of_nonneg_right (toss_mono h s) (by have := p s;grind)

theorem delta_range (a : Law) {c m : Rat} {D : Sample}
    (p : ∀ s, -c ≤ D s ∧ D s ≤ c) (u : a.mean (toss m)=m) :
    0 ≤ delta a c D m ∧ delta a c D m ≤ 2*m*c := by
  constructor
  · apply a.lo;intro s
    exact Rat.mul_nonneg (toss_range _ _).1 (by have := p s;grind)
  · have t := a.mono (f:=fun s => toss m s*(c+D s)) (g:=fun s => toss m s*(2*c))
      (fun s => Rat.mul_le_mul_of_nonneg_left (by have := p s;grind) (toss_range _ _).1)
    rw [a.right,u] at t
    unfold delta;grind

theorem delta_pair (a : Law) {c x y : Rat} {D : Sample}
    (p : ∀ s, -c ≤ D s ∧ D s ≤ c) (u : a.mean (toss x)=x) (v : a.mean (toss y)=y) :
    2*min x y*c ≤ delta a c D x+delta a c (fun s => -D s) y := by
  have left := delta_mono a (fun s => (p s).1) (show min x y ≤ x by grind)
  have right := delta_mono a (D:=fun s => -D s)
    (c:=c) (fun s => by have := p s;grind) (show min x y ≤ y by grind)
  have e : a.mean (toss (min x y))=min x y := by rw [Rat.min_def];split <;> assumption
  have eq : delta a c D (min x y)+delta a c (fun s => -D s) (min x y) = min x y*(2*c) := by
    unfold delta
    rw [←a.add]
    calc
      _ = a.mean (fun s => toss (min x y) s*(2*c)) := a.same (fun _ => by grind)
      _ = _ := by rw [a.right,e]
  grind

namespace ColumnData
variable {V A : Type} (D : ColumnData V A)

def budget (pool : List V) (d : Space V) (r : V) (a : Law) (i : A) :=
  let c := fare d (D.ends i)
  let f := D.flowDiff pool d r i
  if D.late i then
    a.mean f - delta a c f (D.m i) + (if D.keep i then 2*D.m i else D.kappa i)*c
  else if D.keep i then D.kappa i*c else 0

theorem cost_at (pool : List V) (d : Space V) (r : V) {i : A}
    (lo : D.late i → D.m i ≤ D.kappa i) (s : Rat) :
    let c := fare d (D.ends i)
    let f := D.flowDiff pool d r i s
    D.rawCost pool d r s i =
      if D.late i then
        f - toss (D.m i) s*(c+f) + (if D.keep i then 2*toss (D.m i) s else toss (D.kappa i) s)*c
      else if D.keep i then toss (D.kappa i) s*c else 0 := by
  have h : (if D.active s i then potential (distTo d (nearest pool d r (D.small s))) (D.ends i)
      else 0) = (if D.active s i then D.flowDiff pool d r i s else 0) := rfl
  rw [rawCost,atLevel,h]
  simp only [active,wide,toss,matchXor]
  by_cases e : D.late i <;> by_cases k : D.keep i <;> grind

theorem cost_mean (pool : List V) (d : Space V) (r : V) {i : A} {a : Law}
    (ok : D.Exact a) (hi : i ∈ D.es) (lo : D.late i → D.m i ≤ D.kappa i) :
    a.mean (fun s => D.rawCost pool d r s i) = D.budget pool d r a i := by
  rw [a.same (D.cost_at pool d r lo)]
  have b := D.max_mean ok i
  by_cases t : D.late i
  · have m := ok.2 i hi t
    by_cases k : D.keep i
    · simp only [budget,delta,ite_eq_left t,ite_eq_left k]
      rw [a.add,a.sub,a.right,a.scale,m]
    · simp only [budget,delta,ite_eq_left t,ite_eq_right k]
      rw [a.add,a.sub,a.right,b]
  · by_cases k : D.keep i
    · simp only [budget,ite_eq_right t,ite_eq_left k]
      rw [a.right,b]
    · simp only [budget,ite_eq_right t,ite_eq_right k];exact a.const _

theorem cap_delta (pool : List V) (d : Space V) (r : V) (i : A) {a : Law}
    (ok : D.Exact a) :
    delta a (fare d (D.ends i)) (D.flowDiff pool d r i) (D.kappa i) =
      D.kappa i*fare d (D.ends i) + a.mean (D.flowDiff pool d r i) := by
  have eq (s : Rat) : toss (D.kappa i) s*(fare d (D.ends i) + D.flowDiff pool d r i s) =
      toss (D.kappa i) s * fare d (D.ends i) + D.flowDiff pool d r i s := by
    unfold toss
    split
    · grind
    · next k => rw [D.inactive pool d r i s (by grind)];grind
  rw [delta,a.same eq,a.add,a.right,D.max_mean ok]

variable [DecidableEq V] {D} {pool : List V} {r : V} {a : Law}

theorem interval_cap (w : D.Descends) {i : A} (hi : i ∈ D.es) (k : D.late i) :
    D.m i ≤ D.kappa i := by
  have := (w.interval _ hi k).2
  unfold kappa;grind

theorem collected_price (w : D.Descends) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (d : Space V) (home : D.ports r=true) (k : D.Exact a) :
    price d (combine pool a (D.funds pool d r)) ≤ sumOn D.es (D.budget pool d r a) := by
  rw [combine_price pool all nd]
  have u := a.mono (funds_price w all nd d home)
  refine Rat.le_trans u ?_
  rw [←sum_mean a D.es (fun i s => D.rawCost pool d r s i)]
  have e := sumOn_congr D.es (fun i hi => D.cost_mean pool d r k hi (interval_cap w hi))
  rw [e];exact Rat.le_refl

theorem collected_mass (w : D.Descends) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (d : Space V) (home : D.ports r=true) (k : D.Exact a) {S : V → Bool}
    (odd : flips S D.rest=true) (away : ∀ v, D.ports v=true → S v=false)
    {v : V} (least : ∀ u, S u=true → D.Y v ≤ D.Y u) :
    D.Y v ≤ mass S (combine pool a (D.funds pool d r)) := by
  have p := a.mono (funds_cut w all nd d home odd away least)
  rw [k.1] at p
  rw [combine_mass pool all nd]
  exact p

end ColumnData
end Offline2087.Payment
