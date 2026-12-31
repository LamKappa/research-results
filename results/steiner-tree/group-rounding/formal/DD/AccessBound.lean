import DD.Path
/-! Nearest-anchor estimates on the true three-mode recursion. -/
namespace DD
open KSum
noncomputable section

namespace Port
theorem wait_right (a b : Port) (ha : a.lawful) (hb : b.lawful) :
    (a.join b).wait ≤ b.wait := by
  rw [join_comm];exact wait_left b a hb ha

theorem cheaper (a b : Port) : (a.join b).c ≤ a.c+b.c := min_le_left ..
theorem chosen (a b : Port) : (a.join b).c ≤ a.o+b.s :=
  (min_le_right ..).trans (min_le_right ..)
theorem chosen_rev (a b : Port) : (a.join b).c ≤ a.s+b.o :=
  (min_le_right ..).trans (min_le_left ..)
theorem saved (a b : Port) :
    (a.join b).c ≤ a.c+b.c-max 0 (a.premium - b.wait) := by
  rw [le_sub_comm]
  apply max_le
  · exact sub_nonneg.mpr (cheaper a b)
  · unfold premium wait
    linarith [chosen a b]

end Port

namespace Twig
open Finset
variable {V : Type} [DecidableEq V]
variable {R : ℝ} {U : Finset V} {t : BTree V}

/-- Sites in a marked branch can always serve at their nearest distance,
even if the designated nearest leaf is not marked. -/
theorem wait_near (ht : t.Nonneg) (size : t.cost ≤ R) (m : ¬labels t ⊆ U) :
    (table R U t).wait ≤ t.near := by
  have hr := (cost_nonneg ht).trans size
  induction t with
  | tip v =>
    have x : v ∉ U := by simpa using m
    simp [table,x,Port.wait,BTree.near]
  | fork v i a j b h g =>
    have ok := (served R m).trans size
    have nn := BTree.near_nonneg (.fork v i a j b) ht
    obtain ⟨ai,aa,aj,ab⟩ := ht
    rw [BTree.cost] at size
    rw [table] at ok ⊢
    have u := (lawful (U:=U) hr ai).edge aa
    have w := (lawful (U:=U) hr aj).edge ab
    by_cases n : labels i ⊆ U
    · rw [Port.activated (a:=(table R U i).edge a) (missing hr ai n) w ok]
      exact nn
    by_cases d : labels j ⊆ U
    · rw [Port.join_comm] at ok ⊢
      rw [Port.activated (a:=(table R U j).edge b) (missing hr aj d) u ok]
      exact nn
    apply le_min
    · apply (Port.wait_left _ _ u w).trans
      rw [Port.edge_wait,add_comm]
      exact add_le_add le_rfl (h ai (by linarith [cost_nonneg aj]) n)
    · apply (Port.wait_right _ _ u w).trans
      rw [Port.edge_wait,add_comm]
      exact add_le_add le_rfl (g aj (by linarith [cost_nonneg ai]) d)

theorem service_near (ht : t.Nonneg) (size : t.cost ≤ R) (m : ¬labels t ⊆ U) (w : ℝ) :
    ((table R U t).edge w).s ≤ (table R U t).c + (w+t.near) := by
  have b := wait_near ht size m
  unfold Port.wait at b
  simp only [Port.edge]
  linarith

theorem Active.service {d : ℝ} (h : Active U t d)
    (ht : t.Nonneg) (size : t.cost ≤ R) (m : ¬labels t ⊆ U) (w : ℝ) :
    ((table R U t).edge w).s ≤ (table R U t).c + (w+min t.near d) := by
  have b := le_min (wait_near ht size m) (h.bound ht size m)
  unfold Port.wait at b
  simp only [Port.edge]; linarith

/-- Mixed two-leaf branch: the service has zero incremental cost at the site
and exporting its open demand frees at least the claimed remainder. -/
theorem cherry_refund {v a b : V} {l r w : ℝ} (hu : a ∈ U ∨ b ∈ U)
    (t : BTree V) (eq : t = .fork v (.tip a) l (.tip b) r)
    (ht : t.Nonneg) (size : t.cost ≤ R) (m : ¬labels t ⊆ U) :
    max 0 (t.near-w) ≤ ((table R U t).edge w).premium := by
  have active : Active U t 0 := by
    rw [eq]
    exact hu.elim .left .right
  have hi : Inner t := by rw [eq];trivial
  have low := inner_total (U:=U) ((cost_nonneg ht).trans size) hi ht w
  have e : floorLeaf t w = t.near := by simp [eq,floorLeaf,BTree.near]
  rw [e, ← Port.relation] at low
  rw [Port.edge_premium]
  exact max_le_max le_rfl (sub_le_sub_right (by linarith [active.bound ht size m]) _)
end Twig
end
end DD
