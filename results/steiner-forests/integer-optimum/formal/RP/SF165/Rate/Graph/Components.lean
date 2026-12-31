import RP.SF165.Rate.Graph.Internal
import RP.SF165.Rate.Graph.Dimension

/-! Quotient rank inside a chamber. Vertices are identified precisely by
equality under all cut potentials constant on the retained internal edges.
All these identifications are auxiliary. -/
namespace R65.Rate.Graph.Zone
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E}
  {Z : Zone G h} {A : Finset E}

abbrev Tag (Z : Zone G h) (A : Finset E) :=
  {t : V → Bit // ∀ i ∈ Z.inside \ A,t (G.a i)=t (G.b i)}
abbrev Color (Z : Zone G h) (A : Finset E) := Z.Tag A → Bit
def shade (Z : Zone G h) (A : Finset E) (x : V) : Z.Color A := fun t => t.val x
def reduced (Z : Zone G h) (A : Finset E) : Ends (Z.Color A) ↥A :=
  ⟨fun i => Z.shade A (G.a i.val),fun i => Z.shade A (G.b i.val)⟩
def part (Z : Zone G h) (A : Finset E) (t : Z.Color A) :=
  Z.nodes.filter fun x => Z.shade A x = t

theorem part_sub (t : Z.Color A) : Z.part A t ⊆ Z.nodes := filter_subset ..
theorem part_edges (t : Z.Color A) : Z.along (Z.part A t) ⊆ A := by
  intro i hi
  obtain ⟨he,hc⟩ := mem_along.mp hi
  obtain ⟨_,ha,hb⟩ := mem_inside.mp he
  by_contra hn
  have e : Z.shade A (G.a i) = Z.shade A (G.b i) :=
    funext fun u => u.property _ (mem_sdiff.mpr ⟨he,hn⟩)
  exact (G.mem_cut.mp hc) (by simp [part,ha,hb,e])

theorem part_nonempty (ha : A ⊆ Z.inside) {t : Z.Color A} (ht : t ∈ (Z.reduced A).active) :
    (Z.along (Z.part A t)).Nonempty := by
  have h₀ := (mem_filter.mp ht).2
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h₀
  obtain ⟨_,h₁,h₂⟩ := mem_inside.mp (ha i.property)
  refine ⟨i.val,mem_along.mpr ⟨ha i.property,G.mem_cut.mpr ?_⟩⟩
  intro h
  simp only [part,mem_filter,h₁,h₂,true_and] at h
  have he : t = (Z.reduced A).a i ↔ t = (Z.reduced A).b i := by
    change t = Z.shade A (G.a i.val) ↔ t = Z.shade A (G.b i.val)
    simpa only [eq_comm (a:=t)] using h
  apply hi
  simp only [gate,he,sub_self,Pi.zero_apply]

theorem back_local (c : Code G v) (ha : A ⊆ Z.inside)
    (w : ↥A → Bit)
    (hw : w ∈ (combine (fun i : ↥A => (Z.far v).mkQ (v i.val))).ker) :
    ∃ t : Z.Color A → Bit, ∀ i : ↥A,
      w i = t ((Z.reduced A).a i) - t ((Z.reduced A).b i) := by
  let p := (Z.far v).mkQ
  obtain ⟨z,hz,hv⟩ := sum_full A (p ∘ v) w
  let U := A.filter fun i => z i ≠ 0
  have hu : ∑ i ∈ U,v i ∈ Z.far v := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sum]
    change ∑ i ∈ U,(p ∘ v) i = 0
    rw [binary_sum,hv]
    exact LinearMap.mem_ker.mp hw
  obtain ⟨S,_,he⟩ := inner_cut c ((filter_subset ..).trans ha) hu
  change Z.along S = U at he
  have heq (i) (hi : i ∈ Z.inside) : flag (G.cut S) i = flag U i := by
    rw [← he]
    simp [flag,hi]
  have hleg : ∀ i ∈ Z.inside \ A, flag S (G.a i)=flag S (G.b i) := by
    intro i hi
    have ht := heq i (mem_sdiff.mp hi).1
    rw [G.cut_flag] at ht
    exact sub_eq_zero.mp (ht.trans (by simp [U,flag,(mem_sdiff.mp hi).2]))
  refine ⟨fun a => a ⟨flag S,hleg⟩,?_⟩
  intro i
  change w i = flag S (G.a i.val) - flag S (G.b i.val)
  rw [← G.cut_flag,heq i.val (ha i.property),← hz i]
  rcases bit_cases (z i.val) with h|h <;> simp [U,flag,h,i.property]

theorem local_dim (c : Code G v) (ha : A ⊆ Z.inside) :
    A.card ≤ qr v (Z.far v) A ∨
      A.card+1 ≤ qr v (Z.far v) A + (Z.reduced A).active.card := by
  have h := (Z.reduced A).dim_bound (fun i : ↥A => ((Z.far v).mkQ ∘ v) i.val)
    (back_local c ha)
  rw [subtype_rows,Fintype.card_coe] at h
  exact h

end
end R65.Rate.Graph.Zone
