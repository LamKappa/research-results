import ST.Components
/-! Adapted from the formalization of Witness Exchanges for Steiner Forests
with Component or Facility Budgets, v2. This file changes namespaces and
selects the absolute-tape and input-size results. See NOTICE.txt. -/
namespace ST.Concrete
open KSum.BT.One KSum.BT.One.Turing

theorem heads (i : Reg) : i = .main ∨ i = .tmp ∨ i = .aux ∨ i = .saved := by
  cases i <;> simp

theorem alphabet : Fintype.card Symbol = 3 := by simp [Symbol]

theorem controls (p : Machine) : Fintype.card (Control p.count) = 2 * p.count := by
  simp [Control,Nat.mul_comm]

theorem moves (d : Dir) : -1 ≤ d.offset ∧ d.offset ≤ 1 := by
  cases d <;> simp [Dir.offset]

structure Absolute (p : Machine) where
  q : Control p.count
  pos : Reg → ℤ
  memory : Reg → ℤ → Symbol

variable {p : Machine}

/-- A static table selects a head and reads its single current symbol.
One transition may alter only that cell and that head. -/
def step (z : Absolute p) : Option (Absolute p) :=
  let r := p.fetch z.q
  (r.select (z.memory r.tape (z.pos r.tape))).map fun a =>
    ⟨a.dst, fun i => if i = r.tape then z.pos i + a.dir.offset else z.pos i,
      fun i j => if i = r.tape ∧ j = z.pos i then a.write else z.memory i j⟩

def place (p : Machine) (s : p.State) (h : Reg → ℤ) : Absolute p :=
  ⟨s.1,h,fun i j => (s.2.get i).cell (j - h i)⟩

def content (x : List Bool) (j : ℤ) : Symbol :=
  if j < 0 then none else x[j.toNat]?

def isolated (p : Machine) (q : Control p.count) (h : Reg → ℤ) (x : List Bool) : Absolute p :=
  ⟨q,h,fun i j => if i = .main then content x (j - h i) else none⟩

theorem bits (x : List Bool) (j : ℤ) : (Tape.word x).cell j = content x j := by
  cases j with
  | ofNat n =>
    simp only [Tape.word,Tape.cell,Tape.observe,content,List.getElem?_map]
    rw [ite_eq_right (show ¬Int.ofNat n < 0 from not_lt_of_ge (Int.natCast_nonneg n))]
    change ((x[n]?).map some).getD none = x[n]?
    cases x[n]? <;> rfl
  | negSucc n =>
    simp [Tape.word,Tape.cell,Tape.observe,content]

theorem tidy (q : Control p.count) (h : Reg → ℤ) (x : List Bool) :
    place p (q,Tapes.isolated x) h = isolated p q h x := by
  change Absolute.mk q h _ = Absolute.mk q h _
  congr 1
  funext i j
  cases i <;> simp [Tapes.isolated,Tapes.get,bits,content]

theorem next {s t : p.State} (go : p.next s = some t) (h : Reg → ℤ) :
    ∃ h', step (place p s h) = some (place p t h') := by
  obtain ⟨q,z⟩ := s
  obtain ⟨q',z'⟩ := t
  obtain ⟨a,ha,hd,others,selected⟩ := Machine.local_step p go
  let r := p.fetch q
  let h' (i : Reg) := if i = r.tape then h i + a.dir.offset else h i
  refine ⟨h',?_⟩
  unfold step
  dsimp only [place]
  rw [sub_self, ha,Option.map_some,hd]
  apply congrArg some
  congr 1
  funext i j
  by_cases e : i = r.tape
  · subst i
    change (if r.tape = r.tape ∧ j = h r.tape then _ else _) =
      (z'.get r.tape).cell (j-h' r.tape)
    rw [selected]
    have eq : j - h' r.tape + a.dir.offset = j - h r.tape := by
      simp only [h',ite_true]
      omega
    rw [eq]
    simp [r, sub_eq_zero]
  · have ne : i ≠ (p.fetch q).tape := e
    rw [others i ne]
    simp only [h', ite_eq_right e, ne, false_and, ite_false]

theorem stopped {s : p.State} (halt : p.next s = none) (h : Reg → ℤ) :
    step (place p s h) = none := by
  obtain ⟨q,t⟩ := s
  unfold Machine.next Rule.run at halt
  dsimp only at halt
  rw [Option.map_eq_none_iff,Tape.scanned] at halt
  unfold step
  dsimp only [place]
  rw [sub_self,halt]
  rfl

def after : ℕ → Absolute p → Option (Absolute p)
  | 0,z => some z
  | n+1,z => (step z).bind (after n)

theorem simulate {s t : p.State} {n : ℕ} (go : Path p s t n) (h : Reg → ℤ) :
    ∃ h', after n (place p s h) = some (place p t h') := by
  induction go generalizing h with
  | zero => exact ⟨h,rfl⟩
  | tick start _ ih =>
    obtain ⟨k,hk⟩ := next start h
    obtain ⟨l,hl⟩ := ih k
    refine ⟨l,?_⟩
    rw [after,hk,Option.bind_some,hl]

/-- Same time bound with initially zero head positions and just the supplied
input. The main output starts exactly at the final main head and every cell
on the other three tapes is blank. -/
theorem endToEnd {x y : List Bool} {limit : ℕ} (r : Runs p x y limit) :
    ∃ n ≤ limit, ∃ q h,
      after n (isolated p p.entry (fun _ => 0) x) = some (isolated p q h y) ∧
      step (isolated p q h y) = none := by
  obtain ⟨n,b,q,path,halt⟩ := r
  obtain ⟨h,go⟩ := simulate path (fun _ => 0)
  refine ⟨n,b,q,h,?_,?_⟩
  · rw [← tidy,← tidy]
    exact go
  · rw [← tidy]
    exact stopped halt _

end ST.Concrete

namespace ST.InputSize
open KSum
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
end ST.InputSize
