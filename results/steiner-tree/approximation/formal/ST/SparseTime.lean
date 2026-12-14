import ST.Sparse

namespace ST.Sparse
open KSum BT BT.One

theorem fast {Γ : Scope} {g : Γ.I → Wire.Instance}
    (s : Fast Γ (fun i => input (g i))) :
    Fast Γ (fun i => output (g i)) := by
  have raw := Words.read_nat (n:=fun i => (g i).1)
    (r:=fun i => (Wire.dataCodec (g i).1).put (g i).2) s
  have data := (Words.kData (Γ:=Γ) (fun i => (g i).1)).readAlone (x:=fun i => (g i).2) raw.2
  have es : Fast Γ (fun i => Wire.edges (g i)) := data.fst.length.finRange data.fst.listLength
  have edges : GraphData Γ (fun i => Wire.graph (g i)) (fun i => Wire.price (g i)) := by
    constructor
    · intro Δ u e he
      exact (Words.index (data.fst.via u) he).fst
    · intro Δ u e he
      have z := (Words.index (data.fst.via u) he).snd
      exact z.fst.cast.qdiv z.snd.cast
  have names : Fast Γ (fun i => mentions (g i)) := by
    have x := es.map (fun i j => ((Wire.graph (g i)).ends j).1)
      (fun u e he _ => (edges.ends u e he).fst)
    have y := es.map (fun i j => ((Wire.graph (g i)).ends j).2)
      (fun u e he _ => (edges.ends u e he).snd)
    exact (data.snd.fst.append x).append y
  have dom : Fast Γ (fun i => promote (g i) (mentions (g i)) (List.Subset.refl _)) :=
    names.of_put (fun _ => promote_enc ..)
  have d : Time.Known Γ (fun i => system (g i)) := by
    refine ⟨⟨?_,?_⟩,es,data.snd.fst.of_put (fun i => promote_enc (g i) _ (included (g i))),
      dom.domain (fun i => (supported (g i)).1)⟩
    · intro Δ u e he
      exact (edges.ends u e he).of_put (fun _ => rfl)
    exact fun u e he => edges.price u e he
  exact Words.write_option (Words.Efficient.nat Γ).list
    ((d.solve first).optionMap (fun _ => List.map Fin.val) (fun _ _ h _ => Words.vals h))

theorem machine :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ g : Wire.Instance,
      Ran p (input g) (output g) (((input g).length+2)^d) := by
  let base := fun g => (input g).length
  have s : Poly base (fun g => (input g).length) := Poly.base
  have h : Fast (Words.inputScope input base s) output :=
    fast (Γ:=Words.inputScope input base s) (g:=fun i => i) (Words.input_fast input base s)
  obtain ⟨p,d,run⟩ := (Control.words operators (bits:=input) (out:=output) s h).turing
  exact ⟨p,d,fun i => exact_run (run i)⟩

/-- Binary total vertex count, even with arbitrarily many implicit isolated
vertices. No bound on the value of that count in terms of input length. -/
theorem end_to_end :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ {X I : Type} [DecidableEq X] [DecidableEq I]
      [Fintype X] [Fintype I] (g : Network X I) (ts : List X) (w : I → ℚ) (_ : ∀ i, 0≤w i)
      {n m : ℕ} (u : X ≃ Fin n) (e : I ≃ Fin m),
      let wire := Representation.encode g ts w 1 1 1 u e
      let x := input wire
      let y := output wire
      Ran p x y ((x.length+2)^d) ∧
        Returned g ts.toFinset (fun i => (w i:ℝ)) e y ∧
        Readback g ts.toFinset (fun i => (w i:ℝ)) e y := by
  obtain ⟨p,d,h⟩ := machine
  refine ⟨p,d,?_⟩
  intro X I _ _ _ _ g ts w hp n m u e
  let f := Representation.explicit g ts w 1 1 1 u e hp
  have codes (i : I) : (f.e i).val = (e i).val := rfl
  have z : Returned g ts.toFinset (fun i => (w i:ℝ)) e
      (output (Representation.encode g ts w 1 1 1 u e)) := by
    simpa only [Returned,codes] using restored _ f
  exact ⟨h _,z,z.readback⟩

end ST.Sparse
