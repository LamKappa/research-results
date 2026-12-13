import Steiner.Transfer

/-!
# Witness exchanges on explicit finite graphs

K1 with a single four-tape program and a fixed input exponent,
K2 at the unrestricted LP optimum, F1 at each fixed precision and
F2 for the simultaneous partitions of both trees.
-/

namespace KSum.Paper
open BT.One

section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
    {G : Network V E} {ts : List V} {c : E → ℚ} {k a b : ℕ} {g : Wire.Instance}

theorem restored_clean (r : Representation G ts c k a b g)
    (A : Wire.Answer) (s : r.Solution A) : solution G ts.toFinset k (r.restore A) := by
  have data := s.data.data
  obtain ⟨_,_,live⟩ := minimal_solution _ _ _ data.forest data.quota data.minimal
  refine ⟨s.forest,s.quota,?_⟩
  intro e he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨w,hw,walk⟩ := live b hb
  rw [r.labels] at hw
  obtain ⟨v,hv,ev⟩ := Finset.mem_map.mp hw
  refine ⟨v,hv,?_⟩
  have q := r.toRelabel.inv.walk walk
  change Physical.Reach G (r.restore A) (r.v.symm w) (r.v.symm ((Wire.graph g).ends b).1) at q
  have eq : r.v.symm w = v := by rw [← ev,Equiv.toEmbedding_apply,r.v.symm_apply_apply]
  rw [eq] at q
  change Physical.Reach G (r.restore A) v (G.ends (r.toRelabel.inv.e b)).1
  rw [r.toRelabel.inv.ends b]
  exact q

/-- End-to-end guarantees use the charge on the actual bought IDs,
the exact decoded chain, and an optimum with no terminal-free edges. -/
def ComponentAnswer (r : Representation G ts c k a b g) (out : Wire.Tape) : Prop :=
  let T := ts.toFinset
  let price := fun e => (c e : ℝ)
  (out = [false] ∧ ¬ ∃ F, solution G T k F) ∨
  ∃ A, Readback.read out = some A ∧ EndToEnd.Exact g A ∧
    let y := fun i => (Readback.weight A i : ℝ)
    let D := (Readback.value g A : ℝ)
    let C := Physical.bill price (r.restore A)
    solution G T k (r.restore A) ∧
    A.2.2.length ≤ T.card-k ∧
    (∀ i j : Readback.Index A, i ≤ j → refines T (r.pull A i) (r.pull A j)) ∧
    dual G T k price Finset.univ (r.pull A) y ∧
    D = dualValue T k Finset.univ (r.pull A) y ∧
    ∃ opt, IsLeast {z | ∃ F, solution G T k F ∧ Physical.bill price F = z} opt ∧
      IsLeast (Partition.prices G T k price) opt ∧
      IsLeast (values G T k price) (lp G T k price) ∧
      D ≤ lp G T k price ∧ lp G T k price ≤ opt ∧ opt ≤ C ∧
      C ≤ (Real.log 4 + (a:ℝ)/b) * D

variable [Fintype V]

theorem componentAnswer (r : Representation G ts c k a b g) (hw : Wire.wellFormed g) :
    ComponentAnswer r (Wire.machine (Wire.input.put g)) := by
  rcases r.solved hw with ⟨h,no⟩|⟨A,read,s⟩
  · exact Or.inl ⟨h,fun ⟨F,z⟩ => no ⟨F,z.1,z.2.1⟩⟩
  obtain ⟨F,hF,part,attained,low,lp,bought,high,_⟩ := s.guarantee
  have pos (e) : 0 ≤ (c e : ℝ) := by
    rw [← r.price e]; exact EndToEnd.prices_nonneg g (r.e e)
  exact Or.inr ⟨A,read,EndToEnd.exact_cover g A s.data,restored_clean r A s,s.count,
    s.nested,s.feasible,s.value.symm,_,solution_value G _ _ _ pos hF,
    part,attained,low,lp,bought,high⟩
end

/-- K1 for every well-formed encoding of every finite physical graph.
One transition table and one exponent serve every precision. -/
theorem K1 :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ {V E : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] {G : Network V E} {ts : List V} {c : E → ℚ}
      {k a b : ℕ} {g : Wire.Instance} (r : Representation G ts c k a b g),
      Wire.wellFormed g →
      let t := Wire.input.put g
      let out := Wire.machine t
      Turing.Runs p t out (quotaTime d a b t.length) ∧ ComponentAnswer r out := by
  obtain ⟨p,d,run⟩ := quotaRuns
  refine ⟨p,d,?_⟩
  intro V E _ _ _ _ G ts c k a b g r hw t out
  have h := run g hw
  dsimp only at h
  rw [r.numbers.2.1,r.numbers.2.2] at h
  exact ⟨h,componentAnswer r hw⟩

/-- No representation hypothesis is required. The two bijections are
arbitrary names for the vertex and edge records. -/
theorem K1_original :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ {V E : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] (G : Network V E) (ts : List V) (c : E → ℚ)
      (k a b : ℕ) (hc : ∀ e, 0 ≤ c e) {n m : ℕ} (u : V ≃ Fin n) (e : E ≃ Fin m),
      0 < a → a ≤ b →
      let g := Representation.encode G ts c k a b u e
      let r := Representation.explicit G ts c k a b u e hc
      let t := Wire.input.put g
      let out := Wire.machine t
      Wire.wellFormed g ∧ Turing.Runs p t out (quotaTime d a b t.length) ∧ ComponentAnswer r out := by
  obtain ⟨p,d,run⟩ := K1
  refine ⟨p,d,?_⟩
  intro V E _ _ _ _ G ts c k a b hc n m u e ha hab g r t out
  have w := Representation.legal G ts c k a b u e ha hab
  exact ⟨w,run r w⟩

end KSum.Paper

namespace KSum.Paper
open BT.One Facility Facility.Tape

/-- One machine for all encodings at the designated precision. The
opening budget is an input. The output comparison in Represents.Solved
uses every optimum of that input, taking both charges from the same one. -/
theorem F1 (a b : ℕ) :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ {V E : Type} [DecidableEq V] [DecidableEq E]
      {G : Network V E} {js ws : List V} {c : E → ℚ} {φ : V → ℚ} {k : ℕ}
      {g : Instance} (r : Represents G js ws c φ k a b g), wellFormed g →
      let t := input.put g
      let out := machine t
      Turing.Runs p t out ((t.length+2)^d) ∧ r.Solved out := by
  obtain ⟨p,d,run⟩ := siteRuns (horizon a b)
  refine ⟨p,d,?_⟩
  intro V E _ _ G js ws c φ k g r hw t out
  have hh : horizon (epsNum g) (epsDen g) = horizon a b := by
    rw [epsNum,epsDen,r.numbers.2.1,r.numbers.2.2]
  exact ⟨run g hw hh,r.solved hw⟩

section
variable {V E : Type} [DecidableEq V] (G : Network V E) (js ws : List V)
    (c : E → ℚ) (φ : V → ℚ) (k a b : ℕ) {n m : ℕ} (u : V ≃ Fin n) (e : E ≃ Fin m)

/-- Off-site fields all have the fixed value zero. -/
def siteInput : Instance := encode G js ws c (feesOn ws φ) k a b u e

def siteModel (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws, 0 ≤ φ f) :
    Represents G js ws c φ k a b (siteInput G js ws c φ k a b u e) where
  toRepresentation := Representation.explicit G js c k a b u e hc
  siteList := rfl
  siteFee v hv := by
    have h (w) (hw : w ∈ ws) : feesOn ws φ w = φ w := ite_eq_left hw
    let m := explicit G js ws c (feesOn ws φ) k a b u e hc
      (fun w hw => (h w hw).symm ▸ hf w hw)
    exact (m.siteFee v hv).trans (h v hv)

end

/-- The model is constructed for any numbering. Input fees are needed
only at candidates, even if the type of original prices is total. -/
theorem F1_original (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ {V E : Type} [DecidableEq V] [DecidableEq E]
      (G : Network V E) (js ws : List V) (c : E → ℚ) (φ : V → ℚ) (k : ℕ)
      (hc : ∀ e, 0 ≤ c e) (hf : ∀ f ∈ ws, 0 ≤ φ f)
      {n m : ℕ} (u : V ≃ Fin n) (e : E ≃ Fin m),
      let g := siteInput G js ws c φ k a b u e
      let r := siteModel G js ws c φ k a b u e hc hf
      let t := input.put g
      let out := machine t
      wellFormed g ∧ Turing.Runs p t out ((t.length+2)^d) ∧ r.Solved out := by
  obtain ⟨p,d,run⟩ := F1 a b
  refine ⟨p,d,?_⟩
  intro V E _ _ G js ws c φ k hc hf n m u e g r t out
  have w := legal G js ws c (feesOn ws φ) k a b u e ha hab
  exact ⟨w,run r w⟩

end KSum.Paper

/-!
# Explicit input lengths

Compare the actual wire lengths with a count of binary payload bits
and one unit per listed vertex and record. The second count can omit
the zero fee placeholders at noncandidate vertices.
-/
namespace KSum.Paper
open Facility.Tape Bits

def payloadK (g : Wire.Instance) :=
  (g.2.1.map arcBits).sum + ((Wire.terminals g).map idBits).sum +
    bitLength (Wire.quota g) + bitLength (Wire.epsNum g) + bitLength (Wire.epsDen g)

def recordsK (g : Wire.Instance) :=
  1 + g.1 + g.2.1.length + (Wire.terminals g).length + payloadK g

theorem component_length (g : Wire.Instance) :
    (Wire.input.put g).length = g.1 + 5*g.2.1.length + 2*(Wire.terminals g).length +
      6 + 2*payloadK g := by
  let x : Instance := ⟨g.1,g.2,[],[]⟩
  have eq : length x = (Wire.input.put g).length + 2 := by
    change (Wire.unary g.1 ++ ((Wire.dataCodec g.1).put g.2 ++ [false,false])).length = _
    rw [← List.append_assoc,List.length_append]; rfl
  have z := length_exact x
  rw [eq] at z
  change (Wire.input.put g).length + 2 =
    g.1 + g.2.1.length + (Wire.terminals g).length + 0 + 0 + 5 +
    2*((g.2.1.map arcBits).sum + ((Wire.terminals g).map idBits).sum + 0 + 0 +
    bitLength (Wire.quota g) + bitLength (Wire.epsNum g) + bitLength (Wire.epsDen g)) +
    (4*g.2.1.length + (Wire.terminals g).length + 0 + 2*0 + 3) at z
  unfold payloadK; omega

theorem component_size (g : Wire.Instance) :
    recordsK g ≤ (Wire.input.put g).length ∧ (Wire.input.put g).length ≤ 6*recordsK g := by
  rw [component_length,recordsK]; omega

def recorded (r : Fee) := if r = (0,1) then 0 else feeBits r

def recordsF (g : Instance) :=
  recordsK (base g) + (sites g).length + ((sites g).map idBits).sum +
    ((table g).map recorded).sum

private theorem all_fees (l : List Fee) :
    (l.map recorded).sum ≤ (l.map feeBits).sum ∧
      (l.map feeBits).sum ≤ (l.map recorded).sum + 2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    by_cases ha : a = (0,1)
    · have e : feeBits a = 2 := ha.symm ▸ (show feeBits (0,1) = 2 from rfl)
      have d : recorded a = 0 := ite_eq_left ha
      omega
    · have d : recorded a = feeBits a := ite_eq_right ha
      omega

theorem facility_size (g : Instance) (h : wellFormed g) :
    recordsF g ≤ length g ∧ length g ≤ 8 * recordsF g := by
  have z : payload g = payloadK (base g) + ((sites g).map idBits).sum +
      ((table g).map feeBits).sum := by
    unfold payload payloadK arcs customers budget epsNum epsDen
    change _ = ((g.2.1.1.map arcBits).sum + _ + _ + _ + _) + _ + _
    omega
  have n : (base g).1 = g.1 := rfl
  have e : (base g).2.1.length = (arcs g).length := rfl
  have p := all_fees (table g)
  have r := h.2.1
  rw [length_exact,z,headers,numerals,recordsF,recordsK]
  have w : (Wire.terminals (base g)).length = (customers g).length := rfl
  omega

theorem offsite {V E : Type} [DecidableEq V] (G : Network V E) (js ws : List V)
    (c : E → ℚ) (φ : V → ℚ) (k a b : ℕ) {n m : ℕ} (u : V ≃ Fin n) (e : E ≃ Fin m)
    (v : V) (hv : v ∉ ws) :
    record (siteInput G js ws c φ k a b u e) (u v) = (0,1) := by
  refine (record_at G js ws c (Facility.feesOn ws φ) k a b u e v).trans ?_
  rw [Facility.feesOn,ite_eq_right hv]; rfl

end KSum.Paper

#print axioms KSum.Paper.K1
#print axioms KSum.Paper.K1_original
#print axioms KSum.Paper.periods_le
#print axioms KSum.k2
#print axioms KSum.Paper.F1
#print axioms KSum.Paper.F1_original
#print axioms KSum.Balanced.F2
#print axioms KSum.BT.One.Turing.Machine.local_step
#print axioms KSum.BT.One.Turing.Runs.deterministic
#print axioms KSum.BT.One.Turing.Runs.replay
#print axioms KSum.BT.One.Turing.Runs.execute
#print axioms KSum.BT.One.operators
#print axioms KSum.BT.One.Works.turing

#print axioms KSum.Paper.component_size
#print axioms KSum.Paper.facility_size
#print axioms KSum.Paper.offsite
