import ST.ListAll
/-! A single theorem on the concrete answer routine and the external
machine runs. Even noncanonical nonnegative rational records can be used
when the input represents the given graph and prices. -/
namespace ST.Enumerate
open KSum BT BT.One

theorem program :
    ∃ (p : Turing.Machine) (d : ℕ),
      ∀ {X I : Type} [DecidableEq X] [DecidableEq I] [Fintype I]
        {G : Network X I} {ts : List X} {w : I → ℚ} {g : Wire.Instance}
        (r : Representation G ts w 1 1 1 g),
        let x := Wire.input.put g
        let y := answer g
        Ran p x y ((x.length+2)^d) ∧
        Turing.Runs p x y ((InputSize.recordsK g + 2)^(4*d)) ∧
        Returned G ts.toFinset (fun i => (w i:ℝ)) r.e y ∧
        ST.Readback G ts.toFinset (fun i => (w i:ℝ)) r.e y := by
  obtain ⟨p,d,h⟩ := same_execution
  refine ⟨p,d,?_⟩
  intro X I _ _ _ G ts w g r
  have t := restored r
  rw [←answer_eq] at t
  exact ⟨h g,(h g).1.mono (length_poly g d),t,t.readback⟩

theorem original_instance :
    ∃ (p : Turing.Machine) (d : ℕ),
      ∀ {X I : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
        (G : Network X I) (ts : List X) (w : I → ℚ) (_ : ∀ i, 0≤w i)
        {n m : ℕ} (u : X ≃ Fin n) (e : I ≃ Fin m),
        let g := Representation.encode G ts w 1 1 1 u e
        let x := Wire.input.put g
        let y := answer g
        Ran p x y ((x.length+2)^d) ∧
        Returned G ts.toFinset (fun i => (w i:ℝ)) e y ∧
        ST.Readback G ts.toFinset (fun i => (w i:ℝ)) e y := by
  obtain ⟨p,d,h⟩ := same_execution
  refine ⟨p,d,?_⟩
  intro X I _ _ _ _ G ts w c n m u e
  have t := encoded G ts w c u e
  rw [←answer_eq] at t
  exact ⟨h _,t,t.readback⟩
end ST.Enumerate
