import ST.Relabel
/-! Fixed external claim, with the graph restored to the caller's naming. -/
namespace ST
open KSum KSum.Physical KSum.BT

theorem restored {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {ts : List V} {w : E → ℚ} {g : Wire.Instance}
    (f : Representation G ts w 1 1 1 g) :
    Returned G ts.toFinset (fun i => (w i:ℝ)) f.e (word g) := by
  have labels : (model g).terms = ts.toFinset.map f.v.toEmbedding := f.labels
  have val : ∀ j, (w (f.e.symm j):ℝ) = (model g).price j := by
    intro j
    rw [←f.price,Equiv.apply_symm_apply];rfl
  rcases Problem.algorithm (model_good g) with ⟨reject,no⟩|⟨l,yes,nd,h⟩
  · left
    rw [word,reject]
    refine ⟨rfl,?_⟩
    rintro ⟨F,k⟩
    exact no ⟨_,by rw [labels];exact Number.spans_map f.toRelabel k⟩
  right
  let L := l.map f.e.symm
  refine ⟨L,nd.map f.e.symm.injective,?_,?_⟩
  · rw [word,yes,Option.map_some,Words.framed]
    simp [L,List.map_map,Function.comp_def]
  have t := Number.transfer f.toRelabel.inv (c:=(model g).price) (d:=fun i => (w i:ℝ)) val h
  rw [labels,show f.toRelabel.inv.v=f.v.symm by rfl,Relabel.unmap] at t
  have m : L.toFinset = l.toFinset.map f.e.symm.toEmbedding := by
    ext i
    simp only [L,List.mem_toFinset,List.mem_map,Finset.mem_map,Equiv.toEmbedding_apply]
  rw [m]; exact t

theorem encoded {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : Network V E) (ts : List V) (w : E → ℚ) (h : ∀ i,0≤w i)
    {n m : ℕ} (u : V ≃ Fin n) (e : E ≃ Fin m) :
    Returned G ts.toFinset (fun i => (w i:ℝ)) e
      (word (Representation.encode G ts w 1 1 1 u e)) := by
  let f := Representation.explicit G ts w 1 1 1 u e h
  have codes (i : E) : (f.e i).val = (e i).val := by rfl
  simpa only [Returned,codes] using restored f

/-- A single finite bit-machine, a single exponent, all valid finite input
tables and all oracle-free outputs specified in ST.Target. -/
theorem main : Main := by
  obtain ⟨p,d,h⟩ := computed
  refine ⟨p,d,?_⟩
  intro V E _ _ _ _ G ts w hp n m u e
  exact ⟨_,h (Representation.encode G ts w 1 1 1 u e),encoded G ts w hp u e⟩

/-- The same output bound against every feasible vector. No rank
equality, column-size cap or supplied LP optimum is needed. -/
theorem per_vector {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {T : Finset V} {c : E → ℝ} {F : Finset E}
    (h : Guaranteed G T c F) (x : Finset V → ℝ) (hx : rowFeasible G T x) :
    bill c F ≤ factor * objective G T c x := by
  obtain ⟨_,_,_,_,_,opt,_,le⟩ := h
  exact le.trans (mul_le_mul_of_nonneg_left (opt.2 ⟨x,hx,rfl⟩)
    (zero_le_one.trans factor_bounds.1.le))

end ST
