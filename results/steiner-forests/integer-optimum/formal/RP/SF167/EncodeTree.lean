import RP.SF167.Recipe
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}


omit [DecidableEq V] in
theorem take_first_edge (hw : g.walk F x y) (hne : y ≠ x) :
    ∃ i v, g.StepEdge F i x v := by
  have hr := g.walk_symm hw
  unfold walk at hr
  cases hr with
  | refl => exact (hne rfl).elim
  | @snoc v _ _ he =>
    obtain ⟨i,hi,h⟩ := he
    exact ⟨i,v,by simpa [paid] using hi,h.symm⟩

variable [Fintype V]

/-- Removing a single physical ID can only create one additional root. -/
theorem after_step (he : g.StepEdge F i x y) (hw : g.walk F x v)
    (h : v ∉ g.block (F.erase i) x) : g.walk (F.erase i) y v := by
  by_contra hn
  have hx : x ∉ g.block (F.erase i) v :=
    fun h' => h (g.in_block.mpr (g.walk_symm (g.in_block.mp h')))
  have hy := mt g.in_block.mp hn
  have hc : g.closed F (tag (g.block (F.erase i) v)) := by
    intro j hj
    by_cases hm : j=i
    · subst j
      rcases he.2 with e|e <;> simp [tag,e,hx,hy]
    exact g.const_part (g.mem_parts _ _) _ (mem_erase.mpr ⟨hm,hj⟩)
  exact hx ((tagged.mp (g.walk_const hw hc)).mpr (g.block_self _ _))

def rootedPart (g : Net V E D) (F : Finset E) (x : V) := g.partEdges F F (g.block F x)

theorem inside_walk (hw : g.walk F x v) : g.walk (g.rootedPart F x) x v :=
  g.owned_joins (g.mem_parts F x) _ (g.block_self _ _) _ (g.in_block.mpr (g.walk_symm hw))

theorem outside_walk (hw : g.walk F y v) (hx : v ∉ g.block F x) :
    g.walk (F \ g.rootedPart F x) y v := by
  apply g.lift_walk (g.inside_walk hw)
  intro j hj
  obtain ⟨hj',he⟩ := mem_filter.mp hj
  refine mem_sdiff.mpr ⟨hj',?_⟩
  intro hm
  have h' := he.symm.trans (mem_filter.mp hm).2
  exact hx (g.in_block.mpr (g.walk_trans (g.walk_symm hw) (g.block_eq.mp h')))

/-- Arbitrary physical material may have repeated vertices, cycles and
unused edges. A rooted expression still spends at most its distinct bill. -/
theorem to_root (hs : F ⊆ N) (hw : ∀ v ∈ S, g.walk F x v) :
    ∃ b ≤ g.bill F, g.RootCode N x S b := by
  induction F using Finset.strongInductionOn generalizing S x with
  | _ F ih =>
    by_cases hx : S ⊆ {x}
    · exact ⟨0,g.bill_nn _,.spot hx⟩
    obtain ⟨v,hv,hne⟩ := not_subset.mp hx
    obtain ⟨i,y,he⟩ := take_first_edge (hw _ hv) (fun eq => hne (mem_singleton.mpr eq))
    let G := F.erase i
    let U := g.block G x
    let A := g.rootedPart G x
    have hA : A ⊆ G := g.owned_sub _ _ _
    have hG : G ⊂ F := erase_ssubset he.1
    have hl : ∀ q ∈ S ∩ U, g.walk A x q := by
      intro q hq
      exact inside_walk (g.walk_symm (g.in_block.mp (mem_inter.mp hq).2))
    have hr : ∀ q ∈ S \ U, g.walk (G \ A) y q := by
      intro q hq
      obtain ⟨hq',hn⟩ := mem_sdiff.mp hq
      exact outside_walk (after_step he (hw q hq') hn) hn
    obtain ⟨a,ha,h1⟩ := ih A (lt_of_le_of_lt hA hG) (hA.trans (hG.1.trans hs)) hl
    obtain ⟨b,hb,h2⟩ := ih (G \ A) (lt_of_le_of_lt sdiff_subset hG)
      (sdiff_subset.trans (hG.1.trans hs)) hr
    have hn : g.StepEdge N i x y := ⟨hs he.1,he.2⟩
    have hd : Disjoint (S ∩ U) (S \ U) := disjoint_left.mpr fun _ h k =>
      (mem_sdiff.mp k).2 (mem_inter.mp h).2
    have hcost : g.bill G + g.cost i = g.bill F := sum_erase_add _ _ he.1
    refine ⟨a+(g.cost i+b),by linarith only [hcost,ha,hb,g.bill_diff hA],?_⟩
    have eq : S ∩ U ∪ S \ U = S := by ext; simp; tauto
    simpa only [eq] using RootCode.fork h1 (RootCode.lift hn h2) hd

theorem rooted.code (h : g.rooted N x S c) : ∃ b ≤ c, g.RootCode N x S b := by
  obtain ⟨F,hf,hc,hw⟩ := h
  obtain ⟨b,he,hr⟩ := to_root hf hw
  exact ⟨b,he.trans hc,hr⟩

end
end R67.Net
