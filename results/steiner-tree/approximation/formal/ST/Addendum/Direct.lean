import ST.Addendum.Specification
/-! The compressed-input bit program meets all of the above guarantees on
one and the same high-level answer. The primary theorem is left unchanged. -/
namespace ST.Bare
open KSum BT BT.One Physical
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {T : Finset V} {c : E → ℝ} {F : Finset E}

theorem families (h : Guaranteed G T c F) : Families G T c F := by
  intro A I leaves edges x k nn rows
  refine per_components h I leaves edges x k nn ?_
  intro p
  have r := rows _ (Blocks.produces T p)
  rw [Blocks.count] at r
  refine r.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [Blocks.hit_count p (k i hi).1]

theorem quality (hp : ∀ i,0≤c i) (h : Guaranteed G T c F) : Quality G T c F := by
  refine ⟨h.1,tree_connects h.1,?_,?_,?_,families h⟩
  · intro Q hQ
    rw [Blocks.columns_eq h.1.1] at hQ
    have s := Blocks.column_exact hp hQ
    rw [Blocks.price,s.csInf_eq]
    exact s
  · obtain ⟨tree,opt,m,zero,pos,l,le,b⟩ := h
    have u : 0 ≤ bill c F := Finset.sum_nonneg fun i _ => hp i
    have z : 0 ≤ valLP G T c :=
      nonneg_of_mul_nonneg_right (u.trans b) (zero_lt_one.trans factor_bounds.1)
    refine ⟨opt,valLP G T c,Blocks.least_support hp m,by rwa [Blocks.exact_lp hp tree.1],
      z,le,zero,pos,?_,b⟩
    intro sm
    have w := zero_small_lp (c:=c) (G:=G) sm
    have e : opt ≤ bill c ∅ := m.2 ⟨∅,empty_spans sm,rfl⟩
    exact ⟨le_antisymm (by simpa [bill] using e) (z.trans le),w⟩
  intro x hx
  rw [Blocks.prices_eq hp h.1.1]
  exact per_vector h x ((Blocks.feasible_iff h.1.1 x).mp hx)

theorem output {m : ℕ} {d : E ≃ Fin m} {b : List Bool}
    (hp : ∀ i,0≤c i) (r : Returned G T c d b) : Output G T c d b := by
  refine ⟨r.readback.1,?_⟩
  intro ok
  rcases r with ⟨_,bad⟩|⟨l,nd,rfl,p⟩
  · exact (bad ok).elim
  refine ⟨l,nd,rfl,parse_ok _,?_,quality hp p⟩
  intro h
  have e := (tree_small h).mp p.1
  exact ⟨by cases l <;> simp_all only [List.toFinset_cons, Finset.insert_ne_empty],
    returned_vertices h p.1⟩

def identity (g : Input) : Representation (graph g) g.2.2 (price g) 1 1 1 (fill g) where
  v := Equiv.refl _
  e := Equiv.refl _
  ends _ := rfl
  terminals := by change g.2.2 = g.2.2.map id; rw [List.map_id]
  price _ := rfl
  numbers := ⟨rfl,rfl,rfl⟩

theorem raw (g : Input) (_ : valid g) : Output (graph g) g.2.2.toFinset
    (fun i => (price g i:ℝ)) (Equiv.refl _) (answer g) := by
  rw [same]
  have nn (i) : 0≤price g i := by unfold price;positivity
  exact output (fun i => by exact_mod_cast nn i) (Sparse.restored _ (identity g))

theorem named (G : Network V E) (ts : List V) (w : E → ℚ) (hp : ∀ i,0 ≤ w i)
    {n m : ℕ} (u : V ≃ Fin n) (e : E ≃ Fin m) :
    Output G ts.toFinset (fun i => (w i:ℝ)) e (answer (bundled G ts w u e)) := by
  let f := Representation.explicit G ts w 1 1 1 u e hp
  have code (i : E) : (f.e i).val = (e i).val := rfl
  rw [same]
  apply output (fun i => by exact_mod_cast hp i)
  change Returned G ts.toFinset (fun i => (w i:ℝ)) e
    (Sparse.output (Representation.encode G ts w 1 1 1 u e))
  simpa only [Returned,code] using Sparse.restored _ f

/-- There are no auxiliary input fields. The code alphabet, program and
    exponent are fixed before the entire graph or the ID numbering. -/
theorem direct : Claim := by
  obtain ⟨p,d,r⟩ := machine
  have ex (g : Input) : Execution p d g :=
    ⟨(length_bounds g).1,(length_bounds g).2,r g,(r g).1.mono (runtime g d),
      fun _ _ z => z.deterministic (r g).1⟩
  refine ⟨p,d,rfl,factor_bounds.2.1,by norm_num,fun g => ⟨ex g,raw g⟩,?_⟩
  intro X I _ _ _ _ net ts w hp n m u e
  exact ⟨(Representation.legal net ts w 1 1 1 u e (by decide) le_rfl).2.2,ex _,
    named net ts w hp u e⟩
end ST.Bare
