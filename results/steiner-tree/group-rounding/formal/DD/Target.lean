import DD.Physical
import Steiner.Turing

/-! Verification contract. The input consists only of a binary vertex count,
numbered edge records and a terminal list. No cap, advice, or solution. -/
namespace DD
open KSum KSum.BT KSum.BT.One
abbrev Input := (n : ℕ) × List (Wire.Arc n) × List (Fin n)
abbrev Edges (g : Input) := Fin g.2.1.length
def graph (g : Input) : Network (Fin g.1) (Edges g) := ⟨fun i => (g.2.1.get i).1⟩
def valid (g : Input) : Prop := ∀ i : Edges g, 0 < (g.2.1.get i).2.2
def price (g : Input) (i : Edges g) : ℚ := ((g.2.1.get i).2.1:ℚ) / (g.2.1.get i).2.2

def data (n : ℕ) : Wire.Codec (List (Wire.Arc n) × List (Fin n)) :=
  let v := Wire.idCodec n
  let e := (v.pair v).pair (Wire.natCodec.pair Wire.natCodec)
  e.list.pair v.list

def encode (g : Input) : List Bool := Wire.natCodec.put g.1 ++ (data g.1).put g.2

def decode (x : List Bool) : Option Input :=
  (Wire.natCodec.get x).bind fun a =>
    ((data a.1).get a.2).bind fun b =>
      if b.2 = [] then some ⟨a.1,b.1⟩ else none

theorem decode_encode (g : Input) : decode (encode g) = some g := by
  have e := (data g.1).roundtrip g.2 []
  rw [List.append_nil] at e
  simp [decode, encode, Wire.Codec.roundtrip, e]

def parse (y : List Bool) : Option (List ℕ) :=
  match y with
  | true :: t =>
    match Wire.natCodec.list.get t with
    | some (ids,[]) => some ids
    | _ => none
  | _ => none

theorem parse_ids (xs : List ℕ) : parse (true :: Wire.natCodec.list.put xs) = some xs := by
  have e := Wire.natCodec.list.roundtrip xs []
  rw [List.append_nil] at e
  rw [parse, e]

def Output (g : Input) (y : List Bool) : Prop :=
  let G := graph g
  let T := g.2.2.toFinset
  (y = [false] ↔ ¬∃ A : Finset (Edges g), spans G A T) ∧
  ((∃ A : Finset (Edges g), spans G A T) →
    ∃ l : List (Edges g), l.Nodup ∧
      y = true :: Wire.natCodec.list.put (l.map Fin.val) ∧
      parse y = some (l.map Fin.val) ∧
      Quality G T (fun i => (price g i : ℝ)) l.toFinset)

def Delivers (p : Turing.Machine) (d : ℕ) (g : Input) :=
  ∃ y, Turing.Runs p (encode g) y (((encode g).length + 2)^d) ∧
       (∀ z t, Turing.Runs p (encode g) z t → z = y) ∧ Output g y

/-- Existence, with machine and polynomial fixed before reading the instance. -/
def Goal : Prop := ∃ (p : Turing.Machine) (d : ℕ), ∀ g : Input, valid g → Delivers p d g

theorem deliver {p : Turing.Machine} {g : Input} {d : ℕ} {y : List Bool}
    (h : Turing.Runs p (encode g) y (((encode g).length + 2)^d))
    (q : Output g y) : Delivers p d g :=
  ⟨y,h,fun _ _ a => a.deterministic h,q⟩

end DD
