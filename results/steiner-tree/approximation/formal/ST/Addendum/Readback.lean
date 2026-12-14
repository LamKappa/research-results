import ST.Addendum.Direct
import ST.Addendum.FullEquality
/-! Combined readback. Any successful decoding of the actual output of
    this one machine has the stated guarantee against both minima.
    Physical edge identifiers are the only information paid for. -/
namespace ST.Bare
open KSum Physical BT BT.One

section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {G : Network V E} {T : Finset V} {c : E → ℝ} {m : ℕ}
    {d : E ≃ Fin m} {y : List Bool}

def Compared (G : Network V E) (T : Finset V) (c : E → ℝ)
    (d : E ≃ Fin m) (y : List Bool) : Prop :=
  Output G T c d y ∧
  ∀ l : List E, parse y = some (l.map fun i => (d i).val) →
    let L := valLP G T c
    l.Nodup ∧ Quality G T c l.toFinset ∧
    IsLeast (Blocks.values G T c) L ∧ IsLeast (Full.values G T c) L ∧
    bill c l.toFinset ≤ factor * L ∧
    (∀ z, Full.Feasible G T z → bill c l.toFinset ≤ factor * Full.total G T c z)

theorem compare (hp : ∀ i, 0≤c i) (out : Output G T c d y) : Compared G T c d y := by
  refine ⟨out,?_⟩
  intro l read
  have exists_tree : ∃ F, spans G F T := by
    by_contra u
    rw [out.1.mpr u,show parse [false]=none from rfl] at read
    contradiction
  obtain ⟨k,nd,_,kread,_,q⟩ := out.2 exists_tree
  have hinj : Function.Injective (fun i => (d i).val) := Fin.val_injective.comp d.injective
  have eq := (List.map_injective_iff.mpr hinj) (Option.some.inj (read.symm.trans kread))
  subst k
  obtain ⟨_,_,small,full⟩ := Full.equal G T c hp exists_tree
  obtain ⟨_,L,_,first,_,_,_,_,_,bound⟩ := q.2.2.2.1
  have eqL : L = valLP G T c := first.unique small
  rw [eqL] at bound
  refine ⟨nd,q,small,full,bound,?_⟩
  intro z hz
  exact bound.trans (mul_le_mul_of_nonneg_left (full.2 ⟨z,hz,rfl⟩)
    (zero_le_one.trans factor_bounds.1.le))
end

/-- Bare tape, physical full components, unrestricted terminal-subset
    columns, valid fractions (including unnormalized ones) and all public
    numberings. The same answer and the same time bound occur throughout. -/
theorem with_full_columns :
    ∃ (p : Turing.Machine) (d : ℕ),
      factor = (Real.log 4 - 1306/1000000)*(1+1/1000000)/(1-1/1000000) ∧
      factor < (138499114/100000000:ℝ) ∧ (138499114/100000000:ℝ) < 277/200 ∧
      (∀ g : Input, Execution p d g ∧
        (valid g → Compared (graph g) g.2.2.toFinset (fun i => (price g i:ℝ))
          (Equiv.refl _) (answer g))) ∧
      (∀ {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
        (G : Network V E) (ts : List V) (w : E → ℚ) (_ : ∀ i, 0 ≤ w i)
        {n m : ℕ} (u : V ≃ Fin n) (e : E ≃ Fin m),
        let g := bundled G ts w u e
        valid g ∧ Execution p d g ∧ Compared G ts.toFinset (fun i => (w i:ℝ)) e (answer g)) := by
  obtain ⟨p,d,c,r,s,b,n⟩ := direct
  refine ⟨p,d,c,r,s,?_,?_⟩
  · intro g
    have nn (i) : 0 ≤ price g i := by unfold price; positivity
    exact ⟨(b g).1,fun hg => compare (fun i => by exact_mod_cast nn i) ((b g).2 hg)⟩
  intro X I _ _ _ _ G ts w hp k m u e
  obtain ⟨a,h,o⟩ := n G ts w hp u e
  exact ⟨a,h,compare (fun i => by exact_mod_cast hp i) o⟩

end ST.Bare
