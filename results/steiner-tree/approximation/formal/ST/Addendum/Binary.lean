import ST.SparseTime
import ST.Explicit
/-! Direct graph tape. There are no fields for quota, precision, advice,
the number of iterations, a solution, or an LP vector. In particular the
only size information about isolated vertices is the binary integer n. -/

namespace ST.Bare
open KSum BT BT.One

abbrev Input := (n : ℕ) × List (Wire.Arc n) × List (Fin n)
def fill (g : Input) : Wire.Instance := ⟨g.1,g.2.1,g.2.2,1,1,1⟩
def bits (g : Input) : List Bool :=
  let v := Wire.idCodec g.1
  let e := (v.pair v).pair (Wire.natCodec.pair Wire.natCodec)
  Wire.natCodec.put g.1 ++ (e.list.put g.2.1 ++ v.list.put g.2.2)

def trailer : List Bool :=
  Wire.natCodec.put 1 ++ (Wire.natCodec.put 1 ++ Wire.natCodec.put 1)

theorem completion (g : Input) : bits g ++ trailer = Sparse.input (fill g) := by
  simp only [bits,trailer,Sparse.input,fill,Wire.dataCodec,Wire.Codec.pair,List.append_assoc]

def size (g : Input) : ℕ :=
  let w := Bits.bitLength
  let t := (g.2.2.map fun v => w v.val).sum
  let e := (g.2.1.map fun a => w a.1.1.val + w a.1.2.val + (w a.2.1 + w a.2.2)).sum
  1 + w g.1 + g.2.1.length + g.2.2.length + e + t

theorem bit_count (g : Input) :
    (bits g).length = 2 * size g + 3 * g.2.1.length + 1 := by
  have u := congrArg List.length (completion g)
  rw [List.length_append, Sparse.length] at u
  have l : trailer.length = 9 := by decide +kernel
  have b : Bits.bitLength 1 = 1 := by decide +kernel
  have e : @Facility.Tape.arcBits g.1 =
      (fun a => Bits.bitLength a.1.1.val + Bits.bitLength a.1.2.val +
        (Bits.bitLength a.2.1 + Bits.bitLength a.2.2)) := rfl
  have t : @Facility.Tape.idBits g.1 = (fun v => Bits.bitLength v.val) := rfl
  simp only [size,fill,Wire.terminals,InputSize.payloadK,Wire.quota,Wire.epsNum,
    Wire.epsDen,b,l,e,t] at *
  omega

theorem length_bounds (g : Input) :
    size g ≤ (bits g).length ∧ (bits g).length ≤ 5 * size g := by
  rw [bit_count]
  simp only [size]
  omega

/-- High-level answer by ordinary finite enumeration over the appearing
    labels. No materialization of the full vertex range is needed. -/
@[noinline] def runAt (n : ℕ) (g : Input) : List Bool :=
  let a := Sparse.system (fill g)
  if a.terms.card ≤ 1 then true :: Wire.natCodec.list.put []
  else if (Decode.recover a.graph a.terms 1 a.es).isSome then
    Words.framed Wire.natCodec.list
      ((Enumerate.solve a (Fin n)).map (List.map Fin.val))
  else [false]

def answer (g : Input) : List Bool := runAt ports g

theorem same (g : Input) : answer g = Sparse.output (fill g) := by
  simp only [answer,runAt,Enumerate.solve_eq,Sparse.output,Alphabet,Problem.solve]
  split_ifs <;> rfl

theorem machine :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ g : Input,
      Ran p (bits g) (answer g) (((bits g).length+2)^d) := by
  let base := fun g => (bits g).length
  have s : Poly base (fun i => (bits i).length) := Poly.base
  let Γ := Words.inputScope bits base s
  have a : Fast Γ bits := Words.input_fast bits base s
  have b : Fast Γ (fun g => Sparse.input (fill g)) :=
    (a.append (Fast.const trailer)).congr completion
  have h : Fast Γ answer :=
    (Sparse.fast (g:=fill) b).congr fun g => (same g).symm
  obtain ⟨p,d,run⟩ := (Control.words operators (bits:=bits) (out:=answer) s h).turing
  exact ⟨p,d,fun i => exact_run (run i)⟩

theorem runtime (g : Input) (d : ℕ) :
    ((bits g).length+2)^d ≤ (size g+2)^(3*d) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  apply (Nat.add_le_add_right (length_bounds g).2 _).trans
  nlinarith [Nat.zero_le ((size g)^3)]

end ST.Bare
