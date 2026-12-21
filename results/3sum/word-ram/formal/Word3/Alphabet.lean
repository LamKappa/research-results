import Word3.Banks

/-! The Walsh coordinates are over ZMod 2, matching the layout group.
The matrices act on ordinary integers, not on characteristic-two weights. -/
namespace Word3.Banks
open Transform
open scoped Classical

abbrev Bit := ZMod 2

def character (w a : Bit) : ℤ := if w = 1 ∧ a = 1 then -1 else 1

theorem bit_dichotomy (b : Bit) : b = 0 ∨ b = 1 := by
  have h : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  exact h b

def binaryAxis : Kernel Bit Bit (· + ·) where
  input i a := (character i a : ℚ)
  out c i := (character i c : ℚ)/2
  eqn a b c := by
    have he : (Finset.univ : Finset Bit) = {0,1} := by decide
    rw [he]
    have h2 : (1 : Bit) + 1 = 0 := by decide
    rcases bit_dichotomy a with rfl|rfl <;> rcases bit_dichotomy b with rfl|rfl <;>
      rcases bit_dichotomy c with rfl|rfl <;> norm_num [character,h2] <;> decide

def walshAxis : Map binaryAxis where
  front := character
  back c i := character i c
  scale := 2
  pos := by decide
  he _ _ := rfl
  hd c i := by simp [binaryAxis]; ring

variable {G W H V : Type} [DecidableEq G] [DecidableEq H] [Fintype W] [Fintype V]
  {op : G → G → G} {g : H → H → H} {K : Kernel G W op} {L : Kernel H V g}

def Map.tensor (M : Map K) (N : Map L) : Map (K.pair L) where
  front w a := M.front w.1 a.1 * N.front w.2 a.2
  back c w := M.back c.1 w.1 * N.back c.2 w.2
  scale := M.scale * N.scale
  pos := Nat.mul_pos M.pos N.pos
  he w a := by simp [Kernel.pair,M.he,N.he]
  hd c w := by simp [Kernel.pair,M.hd,N.hd]; ring

def bits (i : ℕ) : Kernel (Fin i → Bit) (Fin i → Bit) (· + ·) := binaryAxis.power _
def tags (i j : ℕ) :
    Kernel ((Fin i → Bit) × (Fin j → Bit)) ((Fin i → Bit) × (Fin j → Bit)) (· + ·) :=
  (bits i).pair (bits j)

def maps (i j : ℕ) : Map (tags i j) :=
  (walshAxis.axes (Fin i)).tensor (walshAxis.axes (Fin j))

theorem maps_scale (i j : ℕ) : (maps i j).scale = 2^(i+j) := by
  simp [maps,Map.tensor,Map.axes,walshAxis,pow_add]

end Word3.Banks
