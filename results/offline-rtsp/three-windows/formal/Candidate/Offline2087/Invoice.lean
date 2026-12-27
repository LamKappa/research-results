import Candidate.Offline2087.Bands

/-! Combine (6), (7) and the phase area, using one comparison table.
This reduction concerns the stated cut and incoming-event conditions,
which still have to be supplied by the algorithm. -/
namespace Offline2087.Offer
open OnlineRTSP OnlineRTSP.Network Price
open Tail (R T A cov)

structure Flow (V : Type) where
  vs : List V
  ports : List V
  r : V
  links : Graph V
  labels : List Slot
  X : Slot → Edge V → Rat
  Y : V → Column
  w : Edge V → Rat
  h : Rat

namespace Flow
variable {V : Type} (f : Flow V)
def Z := group f.labels f.X
def base (s : Slot) (e : Edge V) := f.X s e*f.w e
def upper (s : Slot) (e : Edge V) :=
  f.base s e * (basic s.tag f.h s.clock + fraction f.h * edgePrice f.Y s.tag e)

structure Data : Prop where
  home : f.r ∈ f.ports
  incl : f.ports ⊆ f.vs
  clean : f.vs.Nodup
  order : ∀ x ∈ f.vs, ordered (f.Y x)
  length : ∀ e, Within f.vs e → 0 ≤ f.w e
  nn : ∀ s ∈ f.labels, ∀ e ∈ f.links, 0 ≤ f.X s e
  windows : covers 0 f.labels
  big : 36/25 < f.h
  small : f.h ≤ 3/2
  bands : ∀ s ∈ f.labels, s.tag ≤ 3
  phase : ∀ s ∈ f.labels, Phase s.tag f.h s.clock
  budget : ∀ s ∈ f.labels, pay f.links (f.X s) f.w ≤ s.amount
  cap : ∀ i ≤ 3, pay f.links (f.Z i) f.w ≤ Tax.β i
  cuts : ∀ j < 3,
    Tax.Data f.vs f.ports f.links (Tax.before f.Z j) (Tax.beyond f.Z j) (fun x => f.Y x j)

variable {f}
theorem Data.nnZ (k : f.Data) (e : Edge V) (m : e ∈ f.links) (i : Nat) : 0 ≤ f.Z i e := by
  apply nn_sum
  intro s h
  split
  · exact k.nn s h e m
  · exact Rat.le_refl

theorem Data.lam (k : f.Data) : 0 < fraction f.h ∧ fraction f.h ≤ 1 := by
  have t : Phase 0 f.h 0 := by
    refine ⟨k.big,k.small,Rat.le_refl,fun _ => by decide +kernel,?_,?_⟩ <;> omega
  exact ⟨t.rate.1,t.rate.2.1⟩

variable {W : Type} {s : Slot} {e : Edge V} {μ : Mix W} {l r : Event W}

def tagPair (f : Flow V) (s : Slot) (e : Edge V) (μ : Mix W) (l r : Event W) :=
  ∃ x y : Arc, x.Opposite y ∧ x.X=f.Y e.1 ∧ x.Y=f.Y e.2 ∧ x.band=s.tag ∧
    x.cost=f.w e ∧ l.Marginal μ x f.h s.clock (f.X s e) ∧
      r.Marginal μ y f.h s.clock (f.X s e)

theorem Data.pair_bound (k : f.Data) (i : s ∈ f.labels) (j : e ∈ f.links)
    (h : f.tagPair s e μ l r) :
    μ.avg (fun t => l.payment t+r.payment t) ≤ f.upper s e := by
  obtain ⟨x,y,op,a,b,c,d,u,v⟩ := h
  have nn := k.nn s i e j
  obtain ⟨p,pr,value⟩ := simultaneous op u v nn (by rw [c];exact k.phase _ i)
  rw [a,b,c] at pr
  rw [c,d] at value
  have rate := Rat.mul_le_mul_of_nonneg_left (price_le pr) (Rat.le_of_lt k.lam.1)
  have fee := Rat.mul_nonneg nn (k.length e ((k.cuts 0 (by decide)).loc e j))
  apply Rat.le_trans value
  exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.mpr rate) fee

variable [DecidableEq V]
def tree (f : Flow V) := rootedForest f.vs f.ports f.r f.w
def M (f : Flow V) := sumOn f.tree f.w
def phaseCap (f : Flow V) := 1-A/f.h + fraction f.h * (R+cov-T*f.M)

theorem Data.account (k : f.Data) :
    sumOn f.labels (fun s => sumOn f.links (f.upper s)) ≤ f.phaseCap := by
  have extra := Tax.sum_bound (A:=edgePrice f.Y) k.cuts k.home k.incl k.clean k.order
    k.length (fun e m i _ => k.nnZ e m i) k.cap (fun _ _ i _ => ceiling_capped i _ _)
  have head := gross_bill f.labels f.X f.links f.h f.w k.windows
    (by have := k.big;grind) k.phase k.budget
  unfold upper base phaseCap
  rw [billed _ _ _ _ _ _ k.bands]
  exact Rat.le_trans (Rat.add_le_add_right.mpr head)
    (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left extra (Rat.le_of_lt k.lam.1)))

structure Joint (f : Flow V) (μ : Mix W) (invoice : W → Rat)
    (left right : Slot → Edge V → Event W) : Prop where
  marginal : ∀ s ∈ f.labels, ∀ e ∈ f.links, f.tagPair s e μ (left s e) (right s e)
  same : ∀ t ∈ μ.rows, invoice t = sumOn f.labels (fun s => sumOn f.links
    (fun e => (left s e).payment t + (right s e).payment t))

theorem Data.expected (k : f.Data) {invoice : W → Rat} {left right : Slot → Edge V → Event W}
    (h : f.Joint μ invoice left right) : μ.avg invoice ≤ f.phaseCap := by
  rw [μ.agree h.same,μ.sum]
  apply Rat.le_trans _ k.account
  apply sumOn_mono;intro s a
  rw [μ.sum]
  apply sumOn_mono;intro e b
  exact k.pair_bound a b (h.marginal s a e b)

theorem Data.actual (k : f.Data) {invoice : W → Rat} {left right : Slot → Edge V → Event W}
    (h : f.Joint μ invoice left right) {x : W} (p : x ∈ μ.rows) :
    μ.pick invoice x ∈ μ.rows ∧ invoice (μ.pick invoice x) ≤ f.phaseCap := by
  obtain ⟨a,b⟩ := μ.rep invoice p
  exact ⟨a,Rat.le_trans b (k.expected h)⟩

theorem Data.height (k : f.Data) (tight : f.h ≤ f.M+1/2) (mst : f.M ≤ 1)
    {H P : Rat} (small : H ≤ 1/2-Tail.U+P+f.phaseCap) :
    H ≤ Tail.cap+P := by
  refine Tail.scalar_height f.h (1-f.M) (fraction f.h) H P (by have := k.big;grind)
    (by grind) (by grind) k.lam.2 ?_
  rw [show 1-(1-f.M)=f.M by grind]
  have shift (u v w : Rat) (c : H ≤ 1/2-u+P+(1-v+w)) :
      H ≤ 3/2-v-u+P+w := by grind
  exact shift Tail.U (A/f.h) (fraction f.h*(R+cov-T*f.M)) small

end Flow
end Offline2087.Offer
