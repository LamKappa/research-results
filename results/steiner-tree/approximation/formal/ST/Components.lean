import ST.Theorem
/-! Scope of the partition LP comparison. The minimum price of a terminal
set is attained by a physical tree. Any finite family of supplied
connected components, including full components, can be pushed into
the uncapped LP. Repeated leaf sets do not pose a restriction. -/
namespace ST
open KSum Physical
variable {V E A : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {T Q : Finset V} {c : E → ℝ} {F : Finset E}

theorem column_is_tree (hp : ∀ e,0≤c e) (h : Q∈columns G T) :
    ∃ F, Tree G Q F ∧ bill c F = columnCost G c Q ∧
      ∀ L, Tree G Q L → bill c F ≤ bill c L := by
  obtain ⟨Y,k,y,z⟩ := columnCost_spec G T c h
  obtain ⟨X,s,t⟩ := prune_tree k
  have e := le_antisymm ((Finset.sum_le_sum_of_subset_of_nonneg s
    (fun i _ _ => hp i)).trans y.le) (z X t.1)
  exact ⟨X,t,e,fun L a => e.le.trans (z L a.1)⟩

omit [DecidableEq V] [Fintype E] in
theorem all_columns (h : spans G F T) (q : Finset V) :
    q ∈ columns G T ↔ q ⊆ T ∧ 2 ≤ q.card := by
  rw [mem_columns]
  exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a =>
    ⟨a.1,a.2,F,fun x hx y hy => h x (a.1 hx) y (a.1 hy)⟩⟩

noncomputable def aggregate (I : Finset A) (leaves : A → Finset V) (x : A → ℝ) (K : Finset V) :=
  ∑ i∈I, if leaves i=K then x i else 0

omit [Fintype E] in
theorem aggregate_sum (I : Finset A) (leaves : A → Finset V) (x : A → ℝ)
    (h : ∀ i∈I, leaves i ∈ columns G T) (f : Finset V → ℝ) :
    ∑ Q∈columns G T, aggregate I leaves x Q * f Q = ∑ i∈I,x i * f (leaves i) := by
  simp only [aggregate,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq,ite_eq_left (h i hi)]

omit [Fintype E] in
theorem component_rows (I : Finset A) (leaves : A → Finset V) (x : A → ℝ)
    (h : ∀ i∈I, leaves i ∈ columns G T) (nn : ∀ i∈I,0≤x i)
    (row : ∀ π : V → V, (↑(parts T π-1:ℕ):ℝ) ≤
      ∑ i∈I, x i * (↑(parts (leaves i) π-1:ℕ):ℝ)) :
    rowFeasible G T (aggregate I leaves x) := by
  refine ⟨fun _ _ => Finset.sum_nonneg fun i hi => ?_,fun π => ?_⟩
  · split
    · exact nn i hi
    exact le_rfl
  rw [aggregate_sum I leaves x h (fun Q => (↑(parts Q π-1:ℕ):ℝ))]
  exact row π

/-- Every nonnegative real fractional solution on any finite explicit
family of connected components. The endpoint sets need not be distinct,
and components may use additional terminals internally. -/
theorem per_components (p : Guaranteed G T c F) (I : Finset A)
    (leaves : A → Finset V) (support : A → Finset E) (x : A → ℝ)
    (allowed : ∀ i∈I, leaves i ⊆ T ∧ 2 ≤ (leaves i).card ∧ spans G (support i) (leaves i))
    (nn : ∀ i∈I, 0 ≤ x i)
    (row : ∀ π : V → V, (↑(parts T π-1:ℕ):ℝ) ≤
      ∑ i∈I, x i * (↑(parts (leaves i) π-1:ℕ):ℝ)) :
    bill c F ≤ factor * (∑ i∈I, x i * bill c (support i)) := by
  have h : ∀ i∈I, leaves i ∈ columns G T :=
    fun i hi => (mem_columns ..).mpr
      ⟨(allowed i hi).1,(allowed i hi).2.1,_,(allowed i hi).2.2⟩
  have u := per_vector p _ (component_rows I leaves x h nn row)
  rw [objective,aggregate_sum I leaves x h] at u
  apply u.trans
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (zero_le_one.trans factor_bounds.1.le)
  obtain ⟨_,_,_,k⟩ := columnCost_spec G T c (h i hi)
  exact mul_le_mul_of_nonneg_left (k _ (allowed i hi).2.2) (nn i hi)

theorem positive_lp_strict (p : Guaranteed G T c F) (h : 0 < valLP G T c) :
    bill c F < (138499114/100000000:ℝ) * valLP G T c := by
  obtain ⟨_,_,_,_,_,_,_,le⟩ := p
  exact le.trans_lt (mul_lt_mul_of_pos_right factor_bounds.2.1 h)

theorem zero_small_lp (h : T.card ≤ 1) : valLP G T c = 0 := by
  rw [valLP,small_lp h,csInf_singleton]

end ST
