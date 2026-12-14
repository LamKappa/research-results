import ST.FiniteCheck
/-! Completely explicit menu generation. Every cost, predicate and
shape is computed from a finite tuple and the original graph. -/
namespace ST.Enumerate
open KSum BT Deal
set_option synthInstance.maxSize 5000

abbrev ModeCode (Q : Type) :=
  (Role → Q) × Finset Q × Fin 10 × Finset Q × (Q → Lane) × (Q → Fin 5)
abbrev ShapeCode (Q : Type) :=
  Finset Q × (Q → Q → Bool) × (Q → Q × Q) × Finset Q × Finset Q × (Q → Q × Q) ×
    Finset Q × (Q → ModeCode Q)

def unpackMode {Q : Type} (c : ModeCode Q) : Mode Q Q :=
  ⟨c.1,c.2.1,c.2.2.1.val,c.2.2.2.1,c.2.2.2.2.1,fun i => (c.2.2.2.2.2 i).val⟩

def unpack {Q : Type} (z : ShapeCode Q) : Item Q :=
  ⟨⟨z.1,z.2.1⟩,⟨z.2.2.1⟩,z.2.2.2.1,⟨z.2.2.2.2.1,⟨z.2.2.2.2.2.1⟩⟩,
    ⟨z.2.2.2.2.2.2.1,fun i => unpackMode (z.2.2.2.2.2.2.2 i)⟩⟩

variable {Q V E : Type} [DecidableEq Q] [Fintype Q] [Enc Q]
    [DecidableEq V] [DecidableEq E] [Fintype V]

omit [Fintype Q] [Enc Q] in
theorem complete {x : Item Q} (h : x.OK) : unpack (Item.compress ⟨x,h⟩) = x := rfl

def generate (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] [Enc Q] : State V E :=
  (Finset.univ : Finset (ShapeCode Q)).biUnion fun z =>
    if (unpack z).OK then g.offers (unpack z) else ∅

theorem generate_eq (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] [Enc Q] :
    generate g Q = g.menu Q := by
  ext a
  rw [generate,Finset.mem_biUnion,Problem.mem_menu]
  constructor
  · rintro ⟨z,_,k⟩
    split at k
    · rename_i h
      obtain ⟨f,hf,e⟩ := Finset.mem_image.mp k
      exact ⟨unpack z,f,⟨h,(Finset.mem_filter.mp hf).2⟩,e⟩
    exact (Finset.notMem_empty _ k).elim
  rintro ⟨x,f,h,e⟩
  refine ⟨Item.compress ⟨x,h.ok⟩,Finset.mem_univ _,?_⟩
  rw [complete,ite_eq_left h.ok]
  exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.accepts⟩,e⟩

variable [Enc V] [Enc E]
def advance (g : Problem V E) (S : State V E) (n : ℕ) (s : State V E) :=
  let l := (Structure.neighbors S s n).filter (fun t => Structure.check g.terms t)
  let y := Best.choose Structure.energy s (canonical l)
  if Structure.energy s - Structure.energy y ≤ Structure.fee g.terms s then s else y

def loop (g : Problem V E) (S : State V E) (n : ℕ) : ℕ → State V E
  | 0 => g.initial ∩ S
  | k+1 => advance g S n (loop g S n k)

def solve (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] [Enc Q] :
    Option (List E) :=
  if g.terms.card ≤ 1 then some []
  else if (Decode.recover g.graph g.terms 1 g.es).isSome then
    let s := loop g (generate g Q) (Fintype.card Q) g.fuel
    Decode.recover g.graph g.terms 1 (canonical (Structure.opened s))
  else none

theorem solve_eq (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] [Enc Q] :
    solve g Q = g.solve Q := by
  have h (n : ℕ) : loop g (g.menu Q) (Fintype.card Q) n = g.iterate Q n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [loop,ih]
      rfl
  unfold solve Problem.solve
  rw [generate_eq,h]
  rfl

/-- Place the trivial and rejection tests before constructing the port
alphabet. No list of that size is needed to recognize those inputs. -/
@[noinline] def runAt (n : ℕ) (g : Wire.Instance) : List Bool :=
  if (model g).terms.card ≤ 1 then true :: Wire.natCodec.list.put []
  else if (Decode.recover (model g).graph (model g).terms 1 (model g).es).isSome then
    Words.framed Wire.natCodec.list ((solve (model g) (Fin n)).map (List.map Fin.val))
  else [false]

def answer (g : Wire.Instance) : List Bool := runAt ports g

theorem answer_eq (g : Wire.Instance) : answer g = word g := by
  rw [answer,runAt,solve_eq,word,Problem.solve]
  split_ifs <;> rfl

/-- The bit-machine encodes precisely the same answer as the explicit
finite enumeration. No template oracle is an input, even to this routine. -/
theorem same_execution :
    ∃ (p : One.Turing.Machine) (d : ℕ), ∀ g : Wire.Instance,
      Ran p (Wire.input.put g) (answer g) (((Wire.input.put g).length+2)^d) := by
  obtain ⟨p,d,h⟩ := computed
  refine ⟨p,d,fun g => ?_⟩
  rw [answer_eq]
  exact exact_run (h g)
end ST.Enumerate
