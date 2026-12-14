import ST.Absolute
/-! Expanded readback and execution contract. Execution requires no
counter. Valid representations can use non-reduced binary fractions.
All guarantees refer to the same physical output bit string. -/
namespace ST
open KSum BT BT.One Physical

def parse (bits : List Bool) : Option (List ℕ) :=
  match bits with
  | true :: tail =>
    match Wire.natCodec.list.get tail with
    | some (ids,[]) => some ids
    | _ => none
  | _ => none

theorem parse_ok (ids : List ℕ) :
    parse (true :: Wire.natCodec.list.put ids) = some ids := by
  have e := Wire.natCodec.list.roundtrip ids []
  rw [List.append_nil] at e
  rw [parse,e]

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {T : Finset V} {c : E → ℝ} {F : Finset E}
    {b : List Bool} {m : ℕ} {d : E ≃ Fin m}

def Readback (G : Network V E) (T : Finset V) (c : E → ℝ)
    (d : E ≃ Fin m) (bits : List Bool) : Prop :=
  (bits=[false] ↔ ¬∃ P, spans G P T) ∧
  ((∃ P, spans G P T) →
    ∃ l : List E, l.Nodup ∧ parse bits = some (l.map (fun i => (d i).val)) ∧
      Guaranteed G T c l.toFinset ∧
      spans G l.toFinset (vertices G T l.toFinset) ∧
      (T.card≤1 → l=[] ∧ vertices G T l.toFinset = T) ∧
      (∀ x, rowFeasible G T x → bill c l.toFinset ≤ factor * objective G T c x))

theorem Returned.readback (r : Returned G T c d b) : Readback G T c d b := by
  rcases r with ⟨rfl,no⟩|⟨l,nd,rfl,h⟩
  · exact ⟨iff_of_true rfl no,fun hx => (no hx).elim⟩
  have t := h.1
  refine ⟨iff_of_false (by simp) (not_not.mpr ⟨_,t.1⟩),
    fun _ => ⟨l,nd,parse_ok _,h,tree_connects t,?_,per_vector h⟩⟩
  intro n
  have a := (tree_small n).mp t
  have ll : l=[] := by cases l <;> simp_all only [List.toFinset_cons,Finset.insert_ne_empty]
  exact ⟨ll,returned_vertices n t⟩

def Ran (p : Turing.Machine) (x y : List Bool) (t : ℕ) :=
  Turing.Runs p x y t ∧
  (∃ h : p.Halts x, p.execute x h = Turing.Tapes.isolated y) ∧
  (∀ n ≥ t, p.observe n x = some (Turing.Tapes.isolated y)) ∧
  (∃ n ≤ t, ∃ q h,
    Concrete.after n (Concrete.isolated p p.entry (fun _ => 0) x) =
      some (Concrete.isolated p q h y) ∧ Concrete.step (Concrete.isolated p q h y) = none)

theorem exact_run {p : Turing.Machine} {x y t} (h : Turing.Runs p x y t) :
    Ran p x y t := ⟨h,⟨h.halts,h.execute _⟩,fun _ l => h.replay l,Concrete.endToEnd h⟩

theorem length_poly (g : Wire.Instance) (e : ℕ) :
    ((Wire.input.put g).length+2)^e ≤ (InputSize.recordsK g + 2)^(4*e) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have a := (InputSize.component_size g).2
  let n := InputSize.recordsK g
  have h : 6*n + 2 ≤ (n+2)^4 := by
    have e : 6*n+2 ≤ (n+2)^2 * 4 := by nlinarith
    exact e.trans (by rw [show 4=2+2 by decide,pow_add];gcongr; nlinarith)
  exact (Nat.add_le_add_right a _).trans h

/-- One program selected before the graph, also for every encoding
with a valid representation of the prices, not only the canonical one. -/
theorem driver :
    ∃ (p : Turing.Machine) (e : ℕ), ∀ {X I : Type} [DecidableEq X] [DecidableEq I]
      [Fintype I] {g : Network X I} {ts : List X} {w : I → ℚ}
      {input : Wire.Instance} (r : Representation g ts w 1 1 1 input),
      let x := Wire.input.put input
      let out := word input
      Ran p x out ((x.length+2)^e) ∧
      Turing.Runs p x out ((InputSize.recordsK input+2)^(4*e)) ∧
      Readback g ts.toFinset (fun i => (w i:ℝ)) r.e out := by
  obtain ⟨p,d,run⟩ := computed
  exact ⟨p,d,fun {_ _} _ _ _ {_ _ _ input} r =>
    ⟨exact_run (run _),(run _).mono (length_poly input d),(restored r).readback⟩⟩
end ST
