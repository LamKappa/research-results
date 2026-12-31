import DD.Shorten
/-! §4.2. An activation path may use a discount at every single-leaf
junction along the path. The statement is uniform in the mask. -/
namespace DD.Twig
open KSum Finset
variable {V : Type}

/-- Step into i past the other child j. If j is direct and b is too
long to be nearest, b ≥ a + i.near ≥ floorLeaf i a, so there is no rebate. -/
def Step (i j : BTree V) (a b d : ℝ) : Prop :=
  a ≤ d ∨ (Inner i ∧ (∃ v, j = .tip v) ∧ reduced a (floorLeaf i a) b ≤ d)

theorem Step.nonneg {i j : BTree V} {a b d : ℝ} (s : Step i j a b d)
    (ha : 0 ≤ a) : 0 ≤ d := by
  rcases s with le | ⟨_,_,le⟩
  · exact ha.trans le
  · exact (reduced_nonneg ..).trans le

theorem Step.remainder {i j : BTree V} {a b d : ℝ} (s : Step i j a b d)
    (hi : i.Nonneg) (ha : 0 ≤ a) : min (a+i.near) (b+j.near) - d ≤ i.near := by
  rcases s with le | ⟨m,⟨v,rfl⟩,le⟩
  · linarith [min_le_left (a+i.near) (b+j.near)]
  simp only [BTree.near,add_zero]
  by_cases x : b < floorLeaf i a
  · have z := (reduced_nonneg a (floorLeaf i a) b).trans le
    linarith [inner_near m hi a,min_le_right (a+i.near) b]
  · rw [reduced,max_eq_left (sub_nonpos.mpr (le_of_not_gt x)),min_eq_right ha,sub_zero] at le
    linarith [min_le_left (a+i.near) b]

/-- Distance to the parent of an unmarked leaf. -/
inductive Active (U : Finset V) : BTree V → ℝ → Prop
  | left {v u j a b} : u ∈ U → Active U (.fork v (.tip u) a j b) 0
  | right {v i u a b} : u ∈ U → Active U (.fork v i a (.tip u) b) 0
  | downL {v i j a b d l} : Step i j a b l → Active U i d →
      Active U (.fork v i a j b) (l+d)
  | downR {v i j a b d l} : Step j i b a l → Active U j d →
      Active U (.fork v i a j b) (l+d)

variable [DecidableEq V] {R : ℝ} {U : Finset V}
private theorem advance {i j : BTree V} {a b l d : ℝ}
    (hr : 0 ≤ R) (hi : i.Nonneg) (ha : 0 ≤ a) (hj : j.Nonneg) (hb : 0 ≤ b)
    (ok : (((table R U i).edge a).join ((table R U j).edge b)).s ≤ R)
    (step : Step i j a b l) (hd : 0 ≤ d)
    (child : ¬ labels i ⊆ U → (table R U i).wait ≤ d) :
    (((table R U i).edge a).join ((table R U j).edge b)).wait ≤ l+d := by
  have y := (lawful (U:=U) hr hi).edge ha
  have z := (lawful (U:=U) hr hj).edge hb
  by_cases m : labels i ⊆ U
  · rw [Port.activated (a := (table R U i).edge a) (missing hr hi m) z ok]
    exact add_nonneg (step.nonneg ha) hd
  rcases step with le|⟨is,⟨v,rfl⟩,le⟩
  · apply (Port.wait_left _ _ y z).trans
    rw [Port.edge_wait, add_comm]
    exact add_le_add le (child m)
  · rw [add_comm]
    apply le_trans _ (add_le_add (child m) le)
    apply Port.shortened (lawful hr hi) z ha (inner_total hr is hi a)
    intro _
    by_cases u : v ∈ U
    · right
      rw [Port.join_comm] at ok ⊢
      exact Port.activated (missing hr trivial (by simpa using u)) y ok
    · left
      simp [table,u,Port.edge,Port.total,min_eq_left hb]

omit [DecidableEq V] in
theorem Active.nonneg {t : BTree V} {d : ℝ} (h : Active U t d) (ht : t.Nonneg) : 0 ≤ d := by
  induction h with
  | left | right => exact le_rfl
  | downL s _ ih => exact add_nonneg (s.nonneg ht.2.1) (ih ht.1)
  | downR s _ ih => exact add_nonneg (s.nonneg ht.2.2.2) (ih ht.2.2.1)

/-- The s quote uses the *current* c quote, whatever internal
alternatives were used to bound that c. A chain of reductions is allowed. -/
theorem Active.bound {t : BTree V} {d : ℝ} (h : Active U t d)
    (ht : t.Nonneg) (size : t.cost ≤ R) (m : ¬ labels t ⊆ U) :
    (table R U t).wait ≤ d := by
  have hr := (cost_nonneg ht).trans size
  induction h with
  | @left v u j a b hu =>
    have sm := (served R m).trans size
    rw [table] at sm ⊢
    have hx : R ≤ ((table R U (.tip u)).edge a).c := by simp [Port.edge,table,hu]
    exact (Port.activated hx ((lawful hr ht.2.2.1).edge ht.2.2.2) sm).le
  | @right v i u a b hu =>
    have sm := (served R m).trans size
    rw [table, Port.join_comm] at sm ⊢
    have hx : R ≤ ((table R U (.tip u)).edge b).c := by simp [Port.edge,table,hu]
    exact (Port.activated hx ((lawful hr ht.1).edge ht.2.1) sm).le
  | @downL v i j a b d l step act ih =>
    have sm := (served R m).trans size
    obtain ⟨ai,al,aj,ar⟩ := ht
    rw [BTree.cost] at size
    exact advance hr ai al aj ar sm step (act.nonneg ai)
      (fun m => ih ai (by linarith [cost_nonneg aj]) m)
  | @downR v i j a b d l step act ih =>
    have sm := (served R m).trans size
    rw [table,Port.join_comm] at sm ⊢
    obtain ⟨ai,al,aj,ar⟩ := ht
    rw [BTree.cost] at size
    exact advance hr aj ar ai al sm step (act.nonneg aj)
      (fun m => ih aj (by linarith [cost_nonneg ai]) m)
end DD.Twig
