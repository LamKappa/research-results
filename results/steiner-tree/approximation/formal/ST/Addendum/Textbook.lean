import ST.Addendum.Blocks
/-! The LP with actual, unlabeled blocks. The objective minimizes over
acyclic physical edge sets. No rank equation, extra row or cap is imposed. -/
namespace ST.Blocks
open KSum Physical
variable {V E : Type} [DecidableEq V] [DecidableEq E]

def sets (T : Finset V) := T.powerset.filter fun Q => 2 ≤ Q.card

def supports (G : Network V E) (Q : Finset V) (c : E → ℝ) : Set ℝ :=
  {z | ∃ F, Tree G Q F ∧ (∑ i ∈ F, c i) = z}

noncomputable def price (G : Network V E) (Q : Finset V) (c : E → ℝ) :=
  sInf (supports G Q c)

def Feasible (T : Finset V) (x : Finset V → ℝ) : Prop :=
  (∀ Q ∈ sets T, 0 ≤ x Q) ∧
    ∀ P, Partition T P → ((P.card-1 : ℕ):ℝ) ≤
      ∑ Q ∈ sets T, x Q * (((hits P Q).card-1:ℕ):ℝ)

noncomputable def total (G : Network V E) (T : Finset V) (c : E → ℝ) (x : Finset V → ℝ) :=
  ∑ Q ∈ sets T, x Q * price G Q c

def values (G : Network V E) (T : Finset V) (c : E → ℝ) : Set ℝ :=
  {z | ∃ x, Feasible T x ∧ total G T c x = z}

variable {G : Network V E} {T Q : Finset V} {c : E → ℝ} {F : Finset E}

theorem least_support (hp : ∀ i,0≤c i) {z : ℝ} (h : IsLeast (costs G T c) z) :
    IsLeast (supports G T c) z := by
  obtain ⟨F,k,e⟩ := h.1
  obtain ⟨H,sub,t⟩ := prune_tree k
  have a : bill c H ≤ z := (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => hp i)).trans e.le
  refine ⟨⟨H,t,le_antisymm a (h.2 ⟨H,t.1,rfl⟩)⟩,?_⟩
  rintro z ⟨X,k,y⟩
  exact h.2 ⟨X,k.1,y⟩

omit [DecidableEq V] in
theorem columns_eq (h : spans G F T) : sets T = columns G T := by
  ext Q
  rw [sets,Finset.mem_filter,Finset.mem_powerset,all_columns h]

theorem feasible_iff (h : spans G F T) (x : Finset V → ℝ) :
    Feasible T x ↔ rowFeasible G T x := by
  have rows (p : V → V) :
      (∑ Q ∈ columns G T, x Q * (((hits (blocks T p) Q).card-1:ℕ):ℝ)) =
      ∑ Q ∈ columns G T, x Q * ((parts Q p-1:ℕ):ℝ) := by
    refine Finset.sum_congr rfl fun Q k => ?_
    rw [hit_count p ((mem_columns ..).mp k).1]
  rw [Feasible,rowFeasible,columns_eq h]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro l p
    have j := l _ (produces T p)
    rwa [count,rows] at j
  intro l P pr
  obtain ⟨p,rfl⟩ := every pr
  rw [count,rows]
  exact l p

variable [Fintype E]
theorem column_exact (hp : ∀ i,0≤c i) (hQ : Q∈columns G T) :
    IsLeast (supports G Q c) (columnCost G c Q) := by
  obtain ⟨A,t,e,k⟩ := column_is_tree hp hQ
  refine ⟨⟨A,t,e⟩,?_⟩
  rintro z ⟨U,ok,rfl⟩
  exact e.ge.trans (k U ok)

theorem prices_eq (hp : ∀ i,0≤c i) (h : spans G F T) (x : Finset V → ℝ) :
    total G T c x = objective G T c x := by
  rw [total,columns_eq h,objective]
  refine Finset.sum_congr rfl fun Q k => ?_
  rw [price,(column_exact hp k).csInf_eq]

theorem exact_lp (hp : ∀ i,0≤c i) (h : spans G F T) :
    values G T c = admissible G T c := by
  ext z
  simp only [values,admissible,Set.mem_ofPred_eq,prices_eq hp h,feasible_iff h]

end ST.Blocks
