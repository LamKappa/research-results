import RP.Tempo.Size

namespace Tempo
abbrev Word := List ℚ
abbrev pair := QCode.link

inductive Scale
  | cells
  | limbs
  deriving DecidableEq

namespace Scale

/-- A unit charge per rational register, or a binary charge including
the sign, an entry flag, numerator and positive denominator. -/
def volume : Scale → ℚ → ℕ
  | .cells,_ => 1
  | .limbs,x => 4 + x.num.natAbs.log2 + x.den.log2

def size (m : Scale) (x : Word) := (x.map m.volume).sum
variable (m : Scale)

theorem at_least (x : ℚ) : 1 ≤ m.volume x := by
  cases m <;> simp only [volume] <;> omega

theorem header (n : ℕ) : m.volume n ≤ n+4 := by
  cases m
  · simp only [volume];omega
  simp [volume]
  have := Nat.log2_le_self n
  omega

@[simp] theorem empty : m.size [] = 0 := rfl

@[simp] theorem more (a : ℚ) (x : Word) : m.size (a::x) = m.volume a + m.size x := by
  simp [size]

@[simp] theorem append (x y : Word) : m.size (x++y) = m.size x + m.size y := by
  simp [size]

theorem len (x : Word) : x.length ≤ m.size x := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.length_cons,more]
    have := m.at_least a
    omega

theorem pairing (x y : Word) : m.size (pair x y) = m.volume x.length + (m.size x + m.size y) := by
  simp [pair,QCode.link]

theorem upper (x y : Word) : m.size (pair x y) ≤ 4 + 2*m.size x + m.size y := by
  rw [pairing]
  have := m.len x
  have := m.header x.length
  omega

theorem left (x y : Word) : m.size x ≤ m.size (pair x y) := by rw [pairing];omega
theorem right (x y : Word) : m.size y ≤ m.size (pair x y) := by rw [pairing];omega

def fee (x y : Word) := (m.size x + m.size y + 2)^8

theorem rent (x y : Word) : m.size x + m.size y + 1 ≤ m.fee x y := by
  let n := m.size x + m.size y
  exact (Nat.le_succ (n+1)).trans (by
    calc
      n+1+1 = (n+2)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide))

theorem input (x y : Word) : m.size x ≤ m.fee x y := by have := m.rent x y;omega
theorem output (x y : Word) : m.size y ≤ m.fee x y := by have := m.rent x y;omega

end Scale
variable {I : Type} {s : I → ℕ} {x y : I → Word} {m : Scale}

def Measured (s : I → ℕ) (m : Scale) (x : I → Word) := Small s fun i => m.size (x i)

namespace Measured
theorem unit (x : I → Word) : Measured (fun i => m.size (x i)) m x := Small.refl _

theorem fixed (s : I → ℕ) (x : Word) : Measured s m (fun _ => x) :=
  Small.const _ _

theorem pair_up (hx : Measured s m x) (hy : Measured s m y) :
    Measured s m (fun i => pair (x i) (y i)) :=
  ((Small.add (Small.const _ 4) ((Small.const _ 2).mul hx)).add hy).mono
    (fun _ => m.upper ..)

theorem toll (hx : Measured s m x) (hy : Measured s m y) :
    Small s (fun i => m.fee (x i) (y i)) :=
  ((Small.add hx hy).add (Small.const _ 2)).pow 8

theorem crop (hz : Measured s m y) (hk : ∀ i,m.size (x i) ≤ m.size (y i)) :
    Measured s m x := Small.mono hz hk

theorem cost (hx : Measured s m x) : Small s (fun i => m.size (x i)) := hx

theorem pull (hx : Measured s m x) {J : Type} (j : J → I) :
    Measured (fun i => s (j i)) m (fun i => x (j i)) := hx.cost.pull j

end Measured
end Tempo
