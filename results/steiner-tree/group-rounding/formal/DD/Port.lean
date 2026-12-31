import KSum.Trees
import Mathlib.Algebra.Order.Group.MinMax

/-! Numerical port states before and after an edge. A finite sentinel R is
used for an impossible service. Only quotes strictly below R will be decoded. -/
namespace DD
open KSum Finset
noncomputable section

structure Port where
  o : ℝ
  c : ℝ
  s : ℝ

namespace Port
def lawful (a : Port) := 0 ≤ a.o ∧ a.o ≤ a.c ∧ a.c ≤ a.s

def premium (a : Port) := a.c - a.o
def wait (a : Port) := a.s - a.c
def total (a : Port) := a.s - a.o

def edge (a : Port) (w : ℝ) : Port :=
  ⟨min a.c (a.o+w),a.c,a.s+w⟩

def join (a b : Port) : Port :=
  let s := min (a.s+b.o) (a.o+b.s)
  ⟨a.o+b.o,min (a.c+b.c) s,s⟩

variable {a b : Port} {w : ℝ}

theorem lawful.edge (h : a.lawful) (hw : 0 ≤ w) : (a.edge w).lawful := by
  obtain ⟨x,y,z⟩ := h
  exact ⟨le_min (x.trans y) (add_nonneg x hw),min_le_left ..,z.trans (le_add_of_nonneg_right hw)⟩

theorem lawful.join (h : a.lawful) (g : b.lawful) : (a.join b).lawful := by
  obtain ⟨x,y,z⟩ := h
  obtain ⟨u,v,w⟩ := g
  exact ⟨add_nonneg x u, le_min (add_le_add y v) (le_min (add_le_add (y.trans z) le_rfl)
    (add_le_add le_rfl (v.trans w))), min_le_right ..⟩

theorem lawful.c0 (h : a.lawful) : 0 ≤ a.c := h.1.trans h.2.1
theorem lawful.s0 (h : a.lawful) : 0 ≤ a.s := h.c0.trans h.2.2
theorem lawful.p0 (h : a.lawful) : 0 ≤ a.premium := sub_nonneg.mpr h.2.1
theorem lawful.w0 (h : a.lawful) : 0 ≤ a.wait := sub_nonneg.mpr h.2.2
theorem lawful.t0 (h : a.lawful) : 0 ≤ a.total := sub_nonneg.mpr (h.2.1.trans h.2.2)

theorem join_comm (a b : Port) : a.join b = b.join a := by
  simp only [join,add_comm b.o,add_comm b.c,add_comm b.s]
  rw [min_comm (a.s+b.o)]

theorem relation (a : Port) : a.premium + a.wait = a.total := by
  unfold premium wait total; ring

theorem edge_premium (a : Port) (w : ℝ) :
    (a.edge w).premium = max 0 (a.premium-w) := by
  simp only [edge,premium,← max_sub_sub_left,sub_self,sub_add_eq_sub_sub]

theorem edge_wait (a : Port) (w : ℝ) : (a.edge w).wait = a.wait + w := by
  simp only [edge,wait];ring

theorem edge_total (a : Port) (w : ℝ) :
    (a.edge w).total = max (a.wait+w) a.total := by
  rw [← relation,edge_premium,edge_wait,← relation, ← max_add_add_right]
  congr 1 <;> ring

theorem join_total (a b : Port) : (a.join b).total = min a.total b.total := by
  simp only [total,join,← min_sub_sub_right]
  congr 1 <;> ring

theorem join_premium (a b : Port) :
    (a.join b).premium = min (a.premium+b.premium) (min a.total b.total) := by
  rw [← join_total]
  simp only [total,premium,join,← min_sub_sub_right]
  congr 1; ring

theorem join_wait (a b : Port) :
    (a.join b).wait = max 0 (min a.total b.total - a.premium - b.premium) := by
  have aux : (a.join b).wait = (a.join b).total - (a.join b).premium := by
    linarith [relation (a.join b)]
  rw [aux]
  rw [join_premium,join_total,← max_sub_sub_left,sub_self, max_comm,sub_add_eq_sub_sub]

/-- A new request can use either arm in a closed solution. -/
theorem wait_left (a b : Port) (ha : a.lawful) (hb : b.lawful) :
    (a.join b).wait ≤ a.wait := by
  rw [join_wait]
  apply max_le
  · exact ha.w0
  · linarith [min_le_left a.total b.total,relation a,hb.p0]
end Port

namespace Twig
variable {V : Type} [DecidableEq V]
open KSum.BTree

def table (R : ℝ) (U : Finset V) : BTree V → Port
  | .tip v => if v ∈ U then ⟨0,R,R⟩ else ⟨0,0,0⟩
  | .fork _ i a j b => ((table R U i).edge a).join ((table R U j).edge b)

def ask (R : ℝ) (U : Finset V) (t : BTree V) (w : ℝ) :=
  ((table R U t).edge w).o

def labels (t : BTree V) := t.labels.toFinset
@[simp] theorem labels_tip (v : V) : labels (.tip v) = {v} := by simp [labels,BTree.labels]
@[simp] theorem labels_fork (v : V) (i j : BTree V) (a b : ℝ) :
    labels (.fork v i a j b) = labels i ∪ labels j := by simp [labels,BTree.labels]

variable {R : ℝ} {U : Finset V} {t : BTree V}
theorem lawful (hr : 0 ≤ R) (ht : t.Nonneg) : (table R U t).lawful := by
  induction t with
  | tip v => by_cases h : v ∈ U <;> simp [table,h,Port.lawful,hr]
  | fork v i a j b h g =>
    obtain ⟨hi,ha,hj,hb⟩ := ht
    exact ((h hi).edge ha).join ((g hj).edge hb)
end Twig
end
end DD
