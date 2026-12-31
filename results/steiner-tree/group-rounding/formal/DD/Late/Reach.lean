import DD.Late.Insert
import DD.Late.Contact
import DD.Budget.Box
import DD.Budget.Region

namespace DD.Late
open KSum Twig Clock Finset Price Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι)
def sites (t : BTree V) (l : ℝ) := reach t (t.near-l)
def extra (t : BTree V) (k : ℕ) (l : ℝ) := more A 0 k (sites t l)
def bulk (t : BTree V) (k : ℕ) := width (extra A t k)
def part (t : BTree V) (k : ℕ) (r : ℝ) := width (Simple.strip (extra A t k) r)
def space (t : BTree V) := t.near - distance t
def trans (i j : BTree V) (a b : ℝ) :=
  i.near + step i j a b - min (near i a) (near j b)

variable {A} {t i j : BTree V} {v : V} {a b r l : ℝ} {k : ℕ}

theorem spots (m : A.Region t) (l : ℝ) : sites t l ⊆ A.U :=
  (reach_sub _ _).trans m.sub

theorem attended (t : BTree V) (l : ℝ) :
    (sites t l).Nonempty ↔ l ≤ space t := by
  rw [sites,space,reach_iff];constructor <;> intro <;> linarith

theorem empty (h : space t < l) : sites t l = ∅ :=
  not_nonempty_iff_eq_empty.mp (fun q => h.not_ge ((attended ..).mp q))

theorem unvisited (A : World V ι) (k) (h : space t < l) :
    extra A t k l = 0 := by rw [extra,empty h,more_zero]

theorem ex_simple (A : World V ι) (t : BTree V) (k : ℕ) :
    Simple (extra A t k) := (reach_simple t t.near).map _

theorem three_charge (A : World V ι) (B : Finset V) :
    more A 0 4 B ≤ s := by
  refine (cap4_charge A B).trans ?_
  norm_num [e,e₃,e₄,s,δ,δ₃]

theorem safe_extra (m : A.Region t) (k1 : 1 ≤ k) (k4 : k ≤ 4) :
    Budget.Bound (extra A t k) (space t) s := by
  refine ⟨fun _ _ h => unvisited A k h,fun y _ => ⟨more_nn k1 _ (spots m y),?_⟩⟩
  exact (more_mono (by decide) k4 (Subset.refl _) (spots m y)).trans (three_charge ..)

theorem safe_three (m : A.Region t) :
    Budget.Bound (extra A t 3) (space t) (e+e₃) :=
  ⟨fun _ _ h => unvisited A _ h,
    fun y _ => ⟨more_nn (by decide) _ (spots m y),cap3_charge ..⟩⟩

theorem safe_two (m : A.Region t) :
    Budget.Bound (extra A t 2) (space t) e :=
  ⟨fun _ _ h => unvisited A _ h,
    fun y _ => ⟨more_nn (by decide) _ (spots m y),cap2_charge ..⟩⟩

theorem crop_nn (m : A.Region t) (k1 : 1 ≤ k) (k4 : k ≤ 4) (r : ℝ) :
    0 ≤ part A t k r := ((safe_extra m k1 k4).cut r).nn

theorem crop_le (m : A.Region t) (k1 : 1 ≤ k) (k4 : k ≤ 4) (r : ℝ) :
    part A t k r ≤ bulk A t k := by
  have g := safe_extra m k1 k4
  apply ((g.cut r).compare g)
  intro t hy
  rw [Simple.strip];split;exact le_rfl;exact g.nonneg hy

omit [DecidableEq V] in
theorem space_bounds (h : t.Nonneg) : 0 ≤ space t ∧ space t ≤ t.near :=
  ⟨sub_nonneg.mpr (distance_le h),sub_le_self _ (distance_nn h)⟩

omit [DecidableEq V] in
theorem trans_nn (inn : Inner i) (h : i.Nonneg) (ha : 0 ≤ a)
    (j : BTree V) (b : ℝ) : 0 ≤ trans i j a b := by
  have g := (step_ok inn j a b).remainder h ha
  unfold trans near
  linarith

theorem share_left (l : ℝ) (v : V) (i j : BTree V) (a b : ℝ) :
    sites i (l+trans i j a b) ⊆ sites (.fork v i a j b) l := by
  rw [sites,sites,reach,BTree.near]
  refine Subset.trans ?_ subset_union_left
  unfold trans near
  rw [show i.near-(l+(i.near+step i j a b-min (a+i.near) (b+j.near))) =
      min (a+i.near) (b+j.near)-l-step i j a b by ring]

theorem share_right (l : ℝ) (v : V) (i j : BTree V) (a b : ℝ) :
    sites j (l+trans j i b a) ⊆ sites (.fork v i a j b) l := by
  rw [sites,sites,reach,BTree.near]
  refine Subset.trans ?_ subset_union_right
  unfold trans near
  rw [min_comm (b+j.near)]
  rw [show j.near-(l+(j.near+step j i b a-min (a+i.near) (b+j.near))) =
      min (a+i.near) (b+j.near)-l-step j i b a by ring]

theorem travel {u : ℝ} (m : A.Region t) (hk : 3 ≤ k) (hk' : k ≤ 4)
    (c : A.Region i) (h : 0 ≤ u) (sub : ∀ l, sites i (l+u) ⊆ sites t l) :
    bulk A i 3 - (e+e₃)*u ≤ bulk A t k := by
  exact (safe_three c).shift (safe_extra m (by omega) hk') (ex_simple ..) h
    (fun v _ => more_mono (by omega) hk (sub v) (spots m _))

end
end DD.Late
