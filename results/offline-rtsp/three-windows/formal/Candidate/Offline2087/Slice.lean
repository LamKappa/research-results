import Candidate.Offline2087.Core

/-! One column of §4.1. The finite threshold convention is the right limit
of the paper's threshold. Low means Y ≤ r, core means m ≤ r, and the
purchased width is r < κ. No endpoint is counted twice. -/
namespace Offline2087.Payment
open OnlineRTSP OnlineRTSP.Network Price
variable {V A : Type}

/-- Conditions for one late-descendant column on a parent graph. -/
structure ColumnData (V A : Type) where
  es : List A
  ends : A → Edge V
  keep : A → Bool
  late : A → Bool
  Y : V → Rat
  m : A → Rat
  ports : V → Bool

namespace ColumnData
variable (D : ColumnData V A)

def kappa (i : A) := max (D.Y (D.ends i).1) (D.Y (D.ends i).2)
def small (s : Rat) (v : V) := D.ports v || decide (D.Y v ≤ clamp s)
def active (s : Rat) (i : A) := D.late i && decide (D.m i ≤ clamp s)
def wide (s : Rat) (i : A) := decide (clamp s < D.kappa i)
def rest := edges D.es D.ends D.keep
def core (s : Rat) := edges D.es D.ends (D.active s)

structure Descends [DecidableEq V] : Prop where
  quota : ∀ v, 0 ≤ D.Y v ∧ D.Y v ≤ 1
  parent : ∀ v, indeg v (D.es.map D.ends) ≤ 1
  interval : ∀ i ∈ D.es, D.late i → 0 ≤ D.m i ∧ D.m i ≤ D.Y (D.ends i).2
  next : ∀ i ∈ D.es, D.late i → D.m i < D.Y (D.ends i).2 →
    ∃ b ∈ D.es, D.late b ∧ (D.ends b).1=(D.ends i).2 ∧ D.m b ≤ D.m i

def funds [DecidableEq V] (pool : List V) (d : Space V) (r : V) (s : Rat) :=
  buy (patch pool D.es D.ends D.keep (D.active s) (D.wide s) (D.small s)
    (nearest pool d r (D.small s)))

def flowDiff (pool : List V) (d : Space V) (r : V) (i : A) (s : Rat) :=
  potential (distTo d (nearest pool d r (D.small s))) (D.ends i)
def rawCost (pool : List V) (d : Space V) (r : V) (s : Rat) :=
  atLevel d D.ends D.keep (D.active s) (D.wide s) (nearest pool d r (D.small s))

def Exact (a : Law) : Prop :=
  (∀ v, a.mean (toss (D.Y v))=D.Y v) ∧
  (∀ i ∈ D.es, D.late i → a.mean (toss (D.m i)) = D.m i)

theorem max_mean {a : Law} (k : D.Exact a) (i : A) :
    a.mean (toss (D.kappa i)) = D.kappa i := by
  unfold kappa;rw [Rat.max_def];split <;> exact k.1 _

variable [DecidableEq V]

theorem indeg_le {l g : Graph V} (h : l.Sublist g) (v : V) : indeg v l ≤ indeg v g := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons e _ ih => rw [indeg];omega
  | cons_cons e _ ih => rw [indeg,indeg];omega

theorem arrives {v : V} {g : Graph V} (h : 0 < indeg v g) : ∃ e ∈ g, e.2=v := by
  induction g with
  | nil => contradiction
  | cons e g ih =>
    rw [indeg] at h
    by_cases b : v=e.2
    · exact ⟨_,.head _,b.symm⟩
    · rw [ite_eq_right b,Nat.zero_add] at h
      obtain ⟨a,t,k⟩ := ih h
      exact ⟨a,.tail _ t,k⟩

theorem leaves {v : V} {g : Graph V} {e : Edge V} (m : e ∈ g) (id : e.1=v) :
    0 < outdeg v g := by
  induction g with
  | nil => contradiction
  | cons u g ih =>
    rw [outdeg]
    rcases List.mem_cons.mp m with eq|t
    · subst u;rw [ite_eq_left id.symm];omega
    · have := ih t;omega

variable {D} {pool : List V} {d : Space V} {r : V} {a : Law}

theorem escape (w : D.Descends) (all : ∀ v, v ∈ pool) (d : Space V)
    (home : D.ports r=true) (s : Rat) :
    Escape d (D.core s) (D.small s) (nearest pool d r (D.small s)) := by
  apply nearest_escape all d (by simp [small,home])
  · intro v
    exact Nat.le_trans (indeg_le ((List.filter_sublist).map D.ends) v) (w.parent v)
  · intro v t entered
    obtain ⟨e,m,q⟩ := arrives entered
    obtain ⟨i,b,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,z⟩ := List.mem_filter.mp b
    simp only [active,Bool.and_eq_true,decide_eq_true_eq] at z
    have l : clamp s < D.Y v := by unfold small at t;grind
    obtain ⟨j,f,g,u,y⟩ := w.next i p z.1 (by rw [q];grind)
    have a' : D.active s j = true := by
      simp only [active,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨g,Rat.le_trans y z.2⟩
    exact leaves (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨f,a'⟩,rfl⟩) (u.trans q)

theorem funds_cut (w : D.Descends) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (d : Space V) (home : D.ports r=true)
    {S : V → Bool} (odd : flips S D.rest=true) (away : ∀ v, D.ports v=true → S v=false)
    {x : Rat} (lo : ∀ v, S v=true → x ≤ D.Y v) (s : Rat) :
    toss x s ≤ mass S (D.funds pool d r s) := by
  unfold toss
  split
  · next h =>
    refine patch_cut (wide:=D.wide s) (take:=D.keep) (core:=D.active s) (es:=D.es) (ends:=D.ends) all nd (escape w all d home s) ?_ ?_ odd
    · intro v u
      have := lo v;have := away v;unfold small at u;grind
    · intro i _ k
      have := lo (D.ends i).1
      have := lo (D.ends i).2
      simp only [wide,kappa]
      unfold crosses at k
      grind
  · exact mass_nn _ (buy_funded _)

theorem funds_price (w : D.Descends) (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (d : Space V) (home : D.ports r=true) (s : Rat) :
    price d (D.funds pool d r s) ≤ sumOn D.es (D.rawCost pool d r s) :=
  patch_cost _ _ _ all nd (escape w all d home s)

theorem range_diff (w : D.Descends) (all : ∀ v, v ∈ pool) (d : Space V)
    (home : D.ports r=true) (i : A) (s : Rat) :
    -fare d (D.ends i) ≤ D.flowDiff pool d r i s ∧
      D.flowDiff pool d r i s ≤ fare d (D.ends i) :=
  lipschitz (escape w all d home s) _

omit [DecidableEq V] in
theorem inactive (D : ColumnData V A) (pool : List V) (d : Space V) (r : V)
    (i : A) (s : Rat) (h : D.kappa i ≤ clamp s) : D.flowDiff pool d r i s = 0 := by
  unfold kappa at h
  have a : D.small s (D.ends i).1=true := by unfold small;grind
  have b : D.small s (D.ends i).2=true := by unfold small;grind
  unfold flowDiff potential distTo
  rw [nearest,ite_eq_left a,nearest,ite_eq_left b,d.diag,d.diag,Rat.sub_self]

theorem exact_exists (w : D.Descends) (all : ∀ v, v ∈ pool) : ∃ a, D.Exact a := by
  let L := pool.map D.Y ++ D.es.map D.m
  refine ⟨shift L,fun v => ?_,fun i m late => ?_⟩
  · exact shift_exact L (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨v,all v,rfl⟩)))
      (w.quota v).1 (w.quota v).2
  · have b := w.interval i m late
    exact shift_exact L (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,m,rfl⟩)))
      b.1 (Rat.le_trans b.2 (w.quota _).2)

end ColumnData
end Offline2087.Payment
