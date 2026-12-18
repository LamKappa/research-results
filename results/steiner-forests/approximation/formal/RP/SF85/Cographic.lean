import RP.SF85.SparseCode
/-! §8.1 directly on the original multigraph. Contract only P in the
physical solution. The auxiliary labels below are never used as paid edges. -/
namespace R85
open Module Submodule Finset
noncomputable section
open scoped Classical

theorem sum_full {I M : Type} [AddCommGroup M] [Module Bit M] (A : Finset I)
    (s : I → M) (c : ↥A → Bit) :
    ∃ v : I → Bit, (∀ i : ↥A, v i = c i) ∧
      ∑ i ∈ A, v i • s i = ∑ i : ↥A, c i • s i := by
  let v := fun i => if hi : i ∈ A then c ⟨i,hi⟩ else 0
  have h0 : ∀ i : ↥A, v i = c i := by intro i; simp [v,i.property]
  refine ⟨v,h0,?_⟩
  rw [← sum_coe_sort A (fun i => v i • s i)]
  exact sum_congr rfl fun i _ => by rw [h0 i]

theorem mem_rows_iff {I M : Type} [AddCommGroup M] [Module Bit M]
    {s : I → M} {A : Finset I} {x : M} :
    x ∈ rows s A ↔ ∃ v : I → Bit, ∑ i ∈ A, v i • s i = x := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := row_sum_iff.mp h
    obtain ⟨v,_,hv⟩ := sum_full A s c
    exact ⟨v,hv⟩
  · rintro ⟨v,rfl⟩
    exact sum_rows _ _ _

namespace Net
variable {V E D : Type} [DecidableEq E] (g : Net V E D)
variable {P F A G : Finset E} {s : E → Mask D}

theorem differences (h : g.Minimal P F) (v : E → Bit) :
    ∃ l, g.closed P l ∧ ∀ i ∈ F, g.jump l i = v i := by
  have ht : ∀ i : ↥F, ∃ l,
      g.closed P l ∧ g.closed (F.erase i.val) l ∧ g.jump l i.val = 1 := by
    intro i
    obtain ⟨l,hp,hf,hj,_⟩ := g.min_cut h i.property
    exact ⟨l,hp,hf,hj⟩
  choose f hf using ht
  let l := fun x => ∑ e : ↥F, v e.val * f e x
  refine ⟨l,?_,?_⟩
  · intro i hi
    exact sum_congr rfl (fun j _ => by rw [(hf j).1 i hi])
  intro i hi
  unfold jump l
  rw [← sum_sub_distrib,sum_eq_single (⟨i,hi⟩ : ↥F)]
  · rw [← mul_sub]
    change v i * g.jump (f ⟨i,hi⟩) i = _
    rw [(hf ⟨i,hi⟩).2.2,mul_one]
  · intro j _ hne
    have hn : i ≠ j.val := fun eq => hne (Subtype.ext eq.symm)
    rw [(hf j).2.1 _ (mem_erase.mpr ⟨hn,hi⟩),sub_self]
  · simp

omit [DecidableEq E] in
theorem routed_sum (hr : g.Routing P F s) {l : V → Bit} (hl : g.closed P l) :
    ∑ e ∈ F, g.jump l e • s e = g.sig l := by
  funext i
  rw [sum_apply,hr l hl i]
  exact sum_congr rfl fun _ _ => rfl

def admissibleTag (P F A G : Finset E) (l : V → Bit) : Prop :=
    g.closed P l ∧ g.closed (F \ (A ∪ G)) l ∧ g.sig l = 0

theorem tag_row (hr : g.Routing P F s) (ha : A ⊆ F) (hg : G ⊆ F) (hd : Disjoint A G)
    {l : V → Bit} (hl : g.admissibleTag P F A G l) :
    (∑ i ∈ A, g.jump l i • s i) ∈ rows s G := by
  have hh := g.routed_sum hr hl.1
  rw [hl.2.2] at hh
  have he : ∑ i ∈ A ∪ G, g.jump l i • s i = 0 := by
    rw [← hh]
    apply sum_subset (union_subset ha hg)
    intro i hi hn
    simp [jump,hl.2.1 _ (mem_sdiff.mpr ⟨hi,hn⟩)]
  rw [Finset.sum_union hd] at he
  rw [eq_neg_of_add_eq_zero_left he]
  exact Submodule.neg_mem _ (sum_rows G s (g.jump l))

theorem row_tag (h : g.Minimal P F) (hr : g.Routing P F s)
    (ha : A ⊆ F) (hg : G ⊆ F) (hd : Disjoint A G)
    (v : E → Bit) (hv : (∑ i ∈ A, v i • s i) ∈ rows s G) :
    ∃ l, g.admissibleTag P F A G l ∧ ∀ i ∈ A, g.jump l i = v i := by
  obtain ⟨b,hb⟩ := mem_rows_iff.mp (Submodule.neg_mem _ hv)
  let t := fun i => if i ∈ A then v i else if i ∈ G then b i else 0
  obtain ⟨l,hp,hl⟩ := g.differences h t
  have hv1 (i) (hi : i ∈ A) : g.jump l i = v i := by rw [hl i (ha hi)]; simp [t,hi]
  have hv2 (i) (hi : i ∈ G) : g.jump l i = b i := by
    rw [hl i (hg hi)]
    simp [t,hi,disjoint_right.mp hd hi]
  have ho : g.closed (F \ (A ∪ G)) l := by
    intro i hi
    apply sub_eq_zero.mp
    obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
    simp only [mem_union,not_or] at hn
    exact (hl i hi').trans (by simp [t,hn.1,hn.2])
  refine ⟨l,⟨hp,ho,?_⟩,hv1⟩
  have eq : ∑ i ∈ A ∪ G, g.jump l i • s i = ∑ i ∈ F, g.jump l i • s i := by
    apply sum_subset (union_subset ha hg)
    intro i hi hn
    simp [jump,ho _ (mem_sdiff.mpr ⟨hi,hn⟩)]
  rw [← g.routed_sum hr hp,← eq,Finset.sum_union hd]
  rw [sum_congr (rfl : A = A) (fun i hi => congrArg (fun x : Bit => x • s i) (hv1 i hi)),
      sum_congr (rfl : G = G) (fun i hi => congrArg (fun x : Bit => x • s i) (hv2 i hi)),
      hb,add_neg_cancel]


/-- Vertex labels record only equality under the admissible potentials.
This constructs the auxiliary graph without transferring its identifications
into the actual residual connectivity relation. -/
def colorCode (P F A G : Finset E) (x : V) :
    {l : V → Bit // g.admissibleTag P F A G l} → Bit := fun l => l.val x

theorem pull_color (P F A G : Finset E)
    (t : ({l : V → Bit // g.admissibleTag P F A G l} → Bit) → Bit) :
    g.admissibleTag P F A G (fun x => t (g.colorCode P F A G x)) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    apply congrArg t
    funext l
    exact l.property.1 i hi
  · intro i hi
    apply congrArg t
    funext l
    exact l.property.2.1 i hi
  · funext d
    apply sub_eq_zero.mpr
    apply congrArg t
    funext l
    exact sub_eq_zero.mp (congrFun l.property.2.2 d)

abbrev shortRow (s : E → Mask D) (G : Finset E) := (rows s G).mkQ ∘ s

omit [DecidableEq E] in
theorem shortRelation (s : E → Mask D) (G A : Finset E) (v : E → Bit) :
    (fun i : ↥A => v i.val) ∈ (combine (fun i : ↥A => shortRow s G i.val)).ker ↔
    (∑ i ∈ A, v i • s i) ∈ rows s G := by
  rw [LinearMap.mem_ker]
  change (∑ i : ↥A, v i.val • (rows s G).mkQ (s i.val)) = 0 ↔ _
  rw [sum_coe_sort A (fun i => v i • (rows s G).mkQ (s i))]
  rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sum]
  simp only [map_smul]

theorem user_code (h : g.Minimal P F) (hr : g.Routing P F s)
    (ha : A ⊆ F) (hg : G ⊆ F) (hd : Disjoint A G) :
    PotentialCode (fun i : ↥A => shortRow s G i.val)
      (fun i => g.colorCode P F A G (g.ends i.val).1)
      (fun i => g.colorCode P F A G (g.ends i.val).2) := by
  constructor
  · intro t
    let l := fun x => t (g.colorCode P F A G x)
    exact (shortRelation s G A (g.jump l)).mpr (g.tag_row hr ha hg hd (g.pull_color _ _ _ _ t))
  · intro w hw
    obtain ⟨v,hv,_⟩ := sum_full A s w
    have he : (fun i : ↥A => v i.val) = w := funext hv
    rw [← he] at hw
    obtain ⟨l,hl,hx⟩ := g.row_tag h hr ha hg hd v ((shortRelation _ _ _ _).mp hw)
    exact ⟨fun f => f ⟨l,hl⟩,fun i => (hv i).symm.trans (hx i.val i.property).symm⟩

theorem class_bound (h : g.Minimal P F) (hr : g.Routing P F s)
    (ha : A ⊆ F) (hg : G ⊆ F) (hd : Disjoint A G)
    (hn : ∀ i ∈ A, shortRow s G i ≠ 0)
    (hi : Set.InjOn (shortRow s G) A) :
    A.card ≤ dim (rows (shortRow s G) A) ∨
    A.card + 3 ≤ 3 * dim (rows (shortRow s G) A) := by
  have bound := (g.user_code h hr ha hg hd).sparse (fun i => hn _ i.property)
    (fun i j he => Subtype.ext (hi i.property j.property he))
  have im : rows (fun i : ↥A => shortRow s G i.val) univ = rows (shortRow s G) A := by
    unfold rows
    congr 1
    ext x
    constructor
    · rintro ⟨i,_,hi⟩
      exact ⟨_,i.property,hi⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨⟨i,hi⟩,mem_univ _,he⟩
  rw [im,Fintype.card_coe] at bound
  exact bound

end Net
end
end R85
