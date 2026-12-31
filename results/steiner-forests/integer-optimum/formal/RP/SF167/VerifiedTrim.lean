import RP.SF167.NativeTrim
namespace R67.ForestDP
open Finset
variable {V E D R : Type} [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) {w : Leaf V E} {es : List E}
    {g : Net V E D} {A : Finset V} {a : Input V E R}

open Net.Anchored
variable [Fintype V] {vs anchors offer : List V} {p : V → ℚ} {x r : V} {z : V → V}


theorem energy_eq (hvs : ∀ v, v ∈ vs) (hn : vs.Nodup) (z : V → V) :
    energy (built g.ends vs es anchors g.cost p) univ es.toFinset (nodePrice anchors p) z =
      labelling g es.toFinset anchors.toFinset p z := by
  unfold labelling energy
  rw [unary_eq]
  refine congrArg (_+·) (sum_congr rfl ?_)
  intro i hi
  exact pair_eq hvs hn hi _ _

theorem feasible_eq (hvs : ∀ v, v ∈ vs) :
    admissible (built g.ends vs es anchors g.cost p) univ z ↔
      admissible (inputs g es.toFinset anchors.toFinset p) univ z :=
  forall_congr' (fun _ => forall_congr' (fun _ =>
    (built_mem hvs).trans (allowed g _ _ _ _ _).symm))

theorem winner_ok (hvs : ∀ v, v ∈ vs) (hn : vs.Nodup) (hf : g.forest es.toFinset)
    (anchors : List V) (p : V → ℚ) :
    optimal (inputs g es.toFinset anchors.toFinset p) univ es.toFinset
      (Net.Anchored.fee anchors.toFinset p) (winner g.ends vs es anchors g.cost p) := by
  have h0 : (built g.ends vs es anchors g.cost p).ends = g.ends := rfl
  rw [winner,keyed_eq _ (leaves_valid (g:=g) hvs)]
  have ht := solve_correct (leaves_valid hvs) (scheduled h0 es.length
    (List.toFinset_card_le es) hf (subset_univ _)) (nodePrice anchors p)
  refine ⟨(feasible_eq hvs).mp ht.1,?_⟩
  intro z hz
  have h1 := ht.2 z ((feasible_eq hvs).mpr hz)
  rw [energy_eq hvs hn,energy_eq hvs hn] at h1
  exact h1

omit [Fintype V] in
theorem kept_set (es : List E) (z : V → V) :
    (chooseKeep g.ends es z).toFinset=kept g es.toFinset z := by
  ext i
  simp [chooseKeep,kept]

theorem reduce_ok (hvs : ∀ v, v ∈ vs) (hn : vs.Nodup) (hf : g.forest es.toFinset)
    (anchors : List V) (hp : ∀ v, 0 ≤ p v) :
    Minimum g es.toFinset anchors.toFinset p
      (reduce g.ends vs es anchors g.cost p).toFinset := by
  rw [reduce,kept_set]
  exact optimal_projection g hf hp (winner_ok hvs hn hf _ _)

theorem settle_ok (hvs : ∀ v, v ∈ vs) (hn : vs.Nodup) (es : List E)
    (hp : ∀ v, 0 ≤ p v) :
    let T := (settle g.ends vs es g.cost p).toFinset
    T ⊆ es.toFinset ∧ g.Stable T p ∧ g.score T p ≤ g.score es.toFinset p := by
  obtain ⟨hs,hf,he⟩ := keepForest_ok (g:=g) hvs es
  have hh := reduce_ok hvs hn hf [] hp
  have h1 (T) (ht : T ⊆ (keepForest g.ends vs es).toFinset) := hh.lower T ht
  simp only [List.toFinset_nil,ordinary_score] at h1
  exact ⟨hh.sub.trans hs,⟨g.forest_sub hf hh.sub,hp,
    fun _ ht => h1 _ (ht.trans hh.sub)⟩,(h1 _ (Subset.refl _)).trans
      (add_le_add (g.bill_mono hs) (g.min_connection hp he))⟩

end R67.ForestDP
