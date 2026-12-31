import RP.SF167.RouteBase
import RP.SF167.AnchorExchange
namespace R67.ForestDP
open Finset
variable {V E D R : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) {w : Leaf V E} {es : List E}
    {g : Net V E D} {A : Finset V} {a : Input V E R}

variable {x y : V} {vs xs : List V}

def keepForest (vs : List V) : List E → List E
  | [] => []
  | i::l =>
    let W := keepForest vs l
    if seen ends vs W (ends i).1 (ends i).2 then W else i :: W

omit [DecidableEq V] in
theorem walk_transfer {F T : Finset E}
    (hh : ∀ i ∈ F, g.walk T (g.ends i).1 (g.ends i).2)
    (hw : g.walk F x y) : g.walk T x y :=
  g.walk_iff_cut.mpr fun _ h => g.walk_const hw (fun _ hi => g.walk_const (hh _ hi) h)

theorem forest_insert [Fintype V] {F : Finset E} {i : E} (hf : g.forest F)
    (hne : ¬g.walk F (g.ends i).1 (g.ends i).2) : g.forest (insert i F) := by
  have h0 : i ∉ F := fun he => hne (g.walk_edge he)
  intro j hj hw
  rcases mem_insert.mp hj with rfl|h
  · rw [erase_insert h0] at hw;exact hne hw
  have hn : j ≠ i := fun he => h0 (he ▸ h)
  rw [erase_insert_of_ne hn.symm] at hw
  have h1 := hf j h
  have he (v : V) (hv : v=(g.ends j).1 ∨ v=(g.ends j).2) :
      g.walk (F.erase j) v (g.ends i).1 ∨ g.walk (F.erase j) v (g.ends i).2 := by
    by_contra! hx
    rcases hv with rfl|rfl
    · exact h1 (g.unaffected hw hx.1 hx.2)
    exact h1 (g.walk_symm (g.unaffected (g.walk_symm hw) hx.1 hx.2))
  rcases he _ (.inl rfl) with ha|ha <;> rcases he _ (.inr rfl) with hb|hb
  · exact h1 (g.walk_trans ha (g.walk_symm hb))
  · exact hne (g.walk_trans (g.lift_walk (g.walk_symm ha) (erase_subset _ _))
      (g.walk_trans (g.walk_edge h) (g.lift_walk hb (erase_subset _ _))))
  · exact hne (g.walk_trans (g.lift_walk (g.walk_symm hb) (erase_subset _ _))
      (g.walk_trans (g.walk_symm (g.walk_edge h)) (g.lift_walk ha (erase_subset _ _))))
  exact h1 (g.walk_trans ha (g.walk_symm hb))

theorem keepForest_ok [Fintype V] (hvs : ∀ v, v ∈ vs) (es : List E) :
    let F := (keepForest g.ends vs es).toFinset
    F ⊆ es.toFinset ∧ g.forest F ∧ ∀ x y, g.walk es.toFinset x y → g.walk F x y := by
  induction es with
  | nil => exact ⟨Subset.refl _,by simp [Net.forest,keepForest],fun _ _ h => h⟩
  | cons i l ih =>
    obtain ⟨hs,hf,hh⟩ := ih
    simp only [keepForest,List.toFinset_cons]
    split
    next h =>
      have hx := (reachable (g:=g) hvs _ _ _).mp h
      refine ⟨hs.trans (subset_insert _ _),hf,fun _ _ => walk_transfer ?_⟩
      intro j hj
      rcases mem_insert.mp hj with he|he
      · rw [he]; exact hx
      exact hh _ _ (g.walk_edge he)
    next h =>
      have hx := mt ((reachable (g:=g) hvs _ _ _).mpr) h
      simp only [List.toFinset_cons]
      refine ⟨insert_subset_insert i hs,forest_insert hf hx,fun _ _ => walk_transfer ?_⟩
      intro j hj
      rcases mem_insert.mp hj with he|he
      · rw [he];exact g.walk_edge (mem_insert_self _ _)
      exact g.lift_walk (hh _ _ (g.walk_edge he)) (subset_insert _ _)

end R67.ForestDP
