import DD.Budget.Clock
import DD.Reduce.Trim
import DD.Layers
import DD.Orient
/-! A legal part of a reduced tree, with the original common clocks. -/
namespace DD.Budget.World
open KSum Finset Twig Price Clock
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι)

def rate (t : BTree V) := A.μ (labels t)
def load (t : BTree V) := I (A.rate t)
def slice (t : BTree V) := θ (A.rate t)
def extra (t : BTree V) := Δ (A.rate t)

structure Region (t : BTree V) : Prop where
  legal : t.Nonneg
  sorted : Sorted t
  clean : t.labels.Nodup
  sub : labels t ⊆ A.U
  normal : Reduce.Normal A.J A.G A.x t

variable {A} {t i j : BTree V} {a b : ℝ} {v : V}

theorem rep_in (t : BTree V) : t.rep ∈ labels t := List.mem_toFinset.mpr t.rep_mem

theorem survives (t : BTree V) : (labels t).Nonempty := ⟨_,rep_in t⟩

theorem rate_mono (A : World V ι) (sub : labels i ⊆ labels j) : A.rate i ≤ A.rate j :=
  A.rates.toCover.mono sub

theorem upper_left (A : World V ι) (v : V) (i j : BTree V) (a b : ℝ) :
    A.rate i ≤ A.rate (.fork v i a j b) :=
  A.rate_mono (by rw [labels_fork];exact subset_union_left)

theorem upper_right (A : World V ι) (v : V) (i j : BTree V) (a b : ℝ) :
    A.rate j ≤ A.rate (.fork v i a j b) :=
  A.rate_mono (by rw [labels_fork];exact subset_union_right)

namespace Region

theorem left (h : A.Region (.fork v i a j b)) : A.Region i :=
  ⟨h.legal.1,h.sorted.1,(List.nodup_append.mp h.clean).1,
    (union_subset_iff.mp (by simpa only [labels_fork] using h.sub)).1,h.normal.1⟩

theorem right (h : A.Region (.fork v i a j b)) : A.Region j :=
  ⟨h.legal.2.2.1,h.sorted.2.1,(List.nodup_append.mp h.clean).2.1,
    (union_subset_iff.mp (by simpa only [labels_fork] using h.sub)).2,h.normal.2.1⟩

theorem disjoint (h : A.Region (.fork v i a j b)) : Disjoint (labels i) (labels j) := by
  have d : ∀ a ∈ i.labels, ∀ b ∈ j.labels, a ≠ b := (List.nodup_append.mp h.clean).2.2
  exact disjoint_left.mpr fun x hx hy => d x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl

theorem rep (h : A.Region t) : t.rep ∈ A.U := h.sub (rep_in _)

theorem alive (h : A.Region t) : 1 ≤ A.rate t := A.rates.toCover.lower h.sub (survives t)
theorem positive (h : A.Region t) : 0 < A.rate t := zero_lt_one.trans_le h.alive

theorem tip (h : A.Region (.tip v)) : A.rate (.tip v) = 1 := by
  rw [rate,labels_tip];exact A.one h.rep

theorem leaf (h : A.Region (.tip v)) : A.load (.tip v) = s := by
  rw [load,h.tip,I,div_one];exact p_cut

theorem substantial (h : A.Region t) (m : Inner t) : 69/50 < A.rate t := by
  induction t with
  | tip => exact (False.elim m)
  | fork v i a j b l r =>
    by_cases z : Inner i
    · exact (l h.left z).trans_le (A.upper_left ..)
    by_cases y : Inner j
    · exact (r h.right y).trans_le (A.upper_right ..)
    cases i with
    | fork => exact (z trivial).elim
    | tip u =>
      cases j with
      | fork => exact (y trivial).elim
      | tip w =>
        have p : 69/50 < mu A.J A.G A.x {u,w} := h.normal.2.2
        simpa [rate,μ] using p

theorem late_max (h : A.Region t) (m : Inner t) : A.load t ≤ Imax :=
  max_mass (h.substantial m).le

theorem locked (h : A.Region t) : A.last (unmarked (labels t)) = A.load t :=
  A.last_miss h.sub (survives _)

theorem low_mass (h : A.Region t) : 0 ≤ A.load t := mass_nonneg h.positive

theorem sliceOrder (h : A.Region i) (s : labels i ⊆ labels j) :
    A.slice j ≤ A.slice i := θ_mono h.positive (A.rate_mono s)
theorem loadOrder (h : A.Region i) (s : labels i ⊆ labels j) :
    A.load j ≤ A.load i := I_decreasing h.positive (A.rate_mono s)
end Region
end
end DD.Budget.World
