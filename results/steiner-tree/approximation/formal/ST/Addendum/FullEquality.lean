import ST.Addendum.Decompose
/-! Conversion of the LP vectors in both directions, including all rows.
    Neither an optimum nor a vector from either relaxation is an input
    to the approximation algorithm. -/
namespace ST.Full
open KSum Physical
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {G : Network V E} {T : Finset V} {c : E → ℝ} {F : Finset E}

theorem labelled (y : Index V E → ℝ) :
    Feasible G T y ↔ (∀ i∈cols G T,0≤y i) ∧ (∀ p, rank T p ≤ load G T y p) := by
  have e (p : V → V) :
      (∑ i ∈ cols G T, y i * (((Blocks.hits (Blocks.blocks T p) i.1).card-1:ℕ):ℝ)) =
        load G T y p := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Blocks.hit_count p (mem.mp hi).terminal]
    rfl
  rw [Feasible]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h p
    have z := h _ (Blocks.produces T p)
    rw [Blocks.count,e] at z
    exact z
  intro h P k
  obtain ⟨p,rfl⟩ := Blocks.every k
  rw [Blocks.count,e]
  exact h p

/-- Split a cheapest support for each column, then linearly combine
    these decompositions with the input real weights. -/
theorem expand (hp : ∀ i,0≤c i) (k : spans G F T) (x : Finset V → ℝ)
    (hx : Blocks.Feasible T x) :
    ∃ y, Feasible G T y ∧ total G T c y ≤ Blocks.total G T c x := by
  classical
  have row (Q : Finset V) : ∃ y, Q ∈ columns G T →
      (∀ i∈cols G T, 0 ≤ y i) ∧ (∀ p, rank Q p ≤ load G T y p) ∧
        total G T c y ≤ columnCost G c Q := by
    by_cases h : Q ∈ columns G T
    · obtain ⟨H,t,e,_⟩ := columnCost_spec G T c h
      obtain ⟨v,u,b,le⟩ := decompose hp ((mem_columns ..).mp h).1 t
      exact ⟨v,fun _ => ⟨u,b,le.trans_eq e⟩⟩
    exact ⟨fun _ => 0,fun a => (h a).elim⟩
  choose u hu using row
  let y (i : Index V E) := ∑ Q ∈ columns G T, x Q * u Q i
  have commute (z : Index V E → ℝ) :
      (∑ i∈cols G T, y i * z i) =
        ∑ Q ∈ columns G T, x Q * (∑ i∈cols G T,u Q i * z i) := by
    simp only [y,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  obtain ⟨nn,r⟩ := (Blocks.feasible_iff k x).mp hx
  refine ⟨y,(labelled _).mpr ⟨?_,?_⟩,?_⟩
  · intro i h
    exact Finset.sum_nonneg fun Q hQ => mul_nonneg (nn Q hQ) ((hu Q hQ).1 i h)
  · intro p
    rw [load,commute]
    exact (r p).trans (Finset.sum_le_sum (fun Q hQ =>
      mul_le_mul_of_nonneg_left ((hu Q hQ).2.1 p) (nn Q hQ)))
  rw [total,commute,Blocks.prices_eq hp k,objective]
  exact Finset.sum_le_sum fun Q hQ => mul_le_mul_of_nonneg_left
    ((hu Q hQ).2.2) (nn Q hQ)

/-- Repeated leaf sets are aggregated. A minimum physical tree for the
    leaf set costs at most the price of that particular full component. -/
theorem compress (hp : ∀ i,0≤c i) (k : spans G F T) (y : Index V E → ℝ)
    (hy : Feasible G T y) :
    ∃ x, Blocks.Feasible T x ∧ Blocks.total G T c x ≤ total G T c y := by
  have h (i : Index V E) (hi : i∈cols G T) : i.1∈columns G T := by
    have ti := mem.mp hi
    exact (mem_columns ..).mpr ⟨ti.terminal,ti.two,i.2,ti.tree.1⟩
  obtain ⟨nn,r⟩ := (labelled _).mp hy
  let x := aggregate (cols G T) Prod.fst y
  refine ⟨x,(Blocks.feasible_iff k x).mpr (component_rows (cols G T) Prod.fst y h nn r),?_⟩
  rw [Blocks.prices_eq hp k,objective,show x=aggregate (cols G T) Prod.fst y from rfl,
    aggregate_sum (cols G T) Prod.fst y h,total]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (nn i hi)
  obtain ⟨_,_,_,q⟩ := columnCost_spec G T c (h i hi)
  exact q _ (mem.mp hi).tree.1

omit [Fintype V] in
theorem attained (hp : ∀ i,0≤c i) (k : spans G F T) :
    IsLeast (Blocks.values G T c) (valLP G T c) := by
  rw [Blocks.exact_lp hp k]
  by_cases s : T.card ≤ 1
  · rw [zero_small_lp s,small_lp s]
    exact isLeast_singleton
  have nt := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨H,_,tr⟩ := prune_tree k
  rw [same_lp,same_values]
  exact lp_minimum G T 1 c hp ⟨H,tr.2.1,(quota_one nt).mpr tr.1⟩

theorem equal : SameLP := by
  intro X I _ _ _ _ g t d hd ok
  obtain ⟨f,k⟩ := ok
  have l := attained hd k
  refine ⟨expand hd k,compress hd k,l,?_,?_⟩
  · obtain ⟨x,hx,e⟩ := l.1
    obtain ⟨y,hy,le⟩ := expand hd k x hx
    obtain ⟨x',hx',m⟩ := compress hd k y hy
    exact ⟨y,hy,le_antisymm (le.trans_eq e) ((l.2 ⟨x',hx',rfl⟩).trans m)⟩
  rintro z ⟨y,hy,rfl⟩
  obtain ⟨x,hx,u⟩ := compress hd k y hy
  exact (l.2 ⟨x,hx,rfl⟩).trans u

end ST.Full
