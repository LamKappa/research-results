import RP.SF167.BandBuffer
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}
variable {f : Table g N p (L ∪ H)}


theorem two_ports (hs : Spaced p L H k) (hf : f.Short k) (h : g.RootCode N x X c)
    (hr : R ⊆ X) (hl : R ⊆ L ∪ H) (hy : y ∈ X) :
    Carry f k x y R (reduced p R c) := by
  induction h generalizing R with
  | @spot x X hh =>
    have he := mem_singleton.mp (hh hy)
    subst y
    have hc := card_le_card (inter_subset_left.trans (hr.trans hh) : R ∩ H ⊆ {x})
    rw [card_singleton] at hc
    have hm := hs.pos
    refine repack hs hf (Subset.refl R) (empty_subset R) hl (disjoint_empty_right _)
      (by omega) (RootCode.spot (hr.trans hh)).real.head
      (t:=0) (.inl ⟨rfl,rfl,rfl⟩) (by simp)
  | @lift x v i X a he _ ih =>
    have h1 := (ih hr hl hy).lift he
    rwa [show reduced p R (g.cost i+a) = g.cost i+reduced p R a by unfold reduced;ring]
  | @fork x S T a t h1 h2 hd ih ik =>
    have hs' := restrict_split hr
    have hL : R ∩ S ⊆ L ∪ H := inter_subset_left.trans hl
    have hT : R ∩ T ⊆ L ∪ H := inter_subset_left.trans hl
    have hds : Disjoint (R ∩ S) (R ∩ T) := hd.mono inter_subset_right inter_subset_right
    have hsub : R ∩ S ∪ R ∩ T ⊆ L ∪ H := union_subset hL hT
    rcases mem_union.mp hy with hy'|hy'
    · have left := ih inter_subset_right hL hy'
      have right := trim_tree hs hf (h2.restrict inter_subset_right) hT
      have comb := left.grow hs hf right hds hsub
      rwa [← reduced_union hds,hs'] at comb
    · have right := ik inter_subset_right hT hy'
      have left := trim_tree hs hf (h1.restrict inter_subset_right) hL
      have comb := right.grow hs hf left hds.symm (union_subset hT hL)
      rwa [add_comm,union_comm,← reduced_union hds,hs'] at comb

variable [Fintype V]

theorem final_chain (hs : Spaced p L H k) (hf : f.Short k)
    (h : Carry f k x y S u) (hl : S ⊆ L ∪ H) (hp : ∀ v, 0 ≤ p v) :
    f.closedCost x y ≤ u := by
  obtain ⟨A,ha,B,hb,hd,hc,v,a,t,h1,h2,h3⟩ := h
  unfold Table.closedCost
  rcases h2 with ⟨rfl,rfl,rfl⟩|⟨hm,hu,w,s,b,h4,h5,rfl⟩
  · apply (min_le_left _ _).trans
    have h' := hf _ _ _ _ (ha.trans hl) (by omega) h1
    have hh := value_nn hp (A ∩ H)
    unfold Δ at h'
    linarith only [hh,h',h3]
  · have hsize : k ≤ ((A ∪ B) ∩ H).card ∧ ((A ∪ B) ∩ H).card ≤ 3*k := by
      rw [mark_count hd]; omega
    have h6 : g.rooted N x (insert w (A ∪ B)) (a+s) := by
      apply (h1.fuse h4 (mem_insert_self _ _)).sub
      intro v h
      simp at h ⊢; tauto
    have hh := block_ready hs hf ((union_subset ha hb).trans hl) hsize.1 hsize.2 h6
    have hleg := rooted_reach h6 (mem_insert_self _ _)
    have hroute := (Trip.go (q:=f.arc (peak p (L ∪ H))) hleg).thenGo h5
    refine (min_le_right _ _).trans
      ((shortest (route_spec (fun _ _ => f.nonneg le_rfl)) hroute).trans ?_)
    rw [reduced_union hd] at hh
    linarith only [h3,hh]

theorem full_table (hp : ∀ v, 0 ≤ p v) (hs : Spaced p L H k) (hd : d.Covers) :
    Hit g N p ∨ ∃ a : Table g N p (L ∪ H), a.Covers ∧
      ∃ f : Table g N p (L ∪ H), f.Short k ∧ a.toll = f.closedCost := by
  rcases short_table hp hs hd with hit|⟨f,hf⟩
  · exact .inl hit
  rcases finish_band hp f with hit|⟨a,ha⟩
  · exact .inl hit
  refine .inr ⟨a,?_,f,hf,ha⟩
  intro x y R c hr h
  obtain ⟨z,hz,h0⟩ := h.code
  have h1 := two_ports hs hf h0 (subset_insert y R) hr (mem_insert_self _ _)
  rw [ha]
  exact (final_chain hs hf h1 hr hp).trans (by unfold reduced; linarith only [hz])

end Band
end
end R67.Net
