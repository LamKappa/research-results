import BOne.TupleKeys

/-! Compute all index keys from the live left records. Digits are
never copied between the proof and machine for free. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Interval
open Word3 Word3.Ram BOne.Arrays Finset
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {N d M T : X → ℕ} {f g : (x : X) → Fin (N x) → ℕ}

structure Data (C : Context X) (N d : X → ℕ)
    (f g : (x : X) → Fin (N x) → ℕ) : Prop where
  width : Width C d
  count : NatFast C N
  size : ∀ x, N x ≤ 2^d x
  left : ReadEach C N f
  right : ReadEach C N g
  range : ∀ x i, f x i < 2^d x ∧ g x i < 2^d x

theorem Data.pull (h : Data C N d f g) (e : Embeds E C π) :
    Data E (N ∘ π) (d ∘ π) (fun y => f (π y)) (fun y => g (π y)) :=
  ⟨h.width.pull e,e.nat h.count,fun _ => h.size _,
    fun i => h.left (e.chain i),fun i => h.right (e.chain i),fun _ => h.range _⟩

theorem Data.blank (h : Data C N d f g) : Data C N d f (fun _ _ => 0) :=
  ⟨h.width,h.count,h.size,h.left,fun _ _ _ => NatFast.const _ 0,
    fun x i => ⟨(h.range x i).1,Nat.pow_pos (by decide : 0 < 2)⟩⟩

theorem addr_fast {a x k b : X → ℕ} (w : Width C d) (h₁ : NatFast C a)
    (h₂ : NatFast C x) (h₃ : NatFast C k) (h₄ : NatFast C b) :
    NatFast C (fun y => address (d y) (a y) (x y) (k y) (b y)) :=
  let h := w.capacity 2
  ((((h₁.mul h).add h₂).mul h).add h₃).mul h |>.add h₄

def rows (N d : X → ℕ) (x : X) := N x*(d x+1)
def words (N d : X → ℕ) := Dict.room (rows N d) (fun x => 4*d x)

theorem Data.input (h : Data C N d f g) :
    Dict.Input C (fun x => 4*d x) (N:=rows N d)
      (fun x => codes (d x) (f x) (g x)) (fun _ _ => 1) := by
  have c := h.width.read.add (.const C 1)
  refine ⟨h.count.mul c,h.width.left 4,?_,fun _ _ _ => Ram.Fast.const _ 1,?_⟩
  · intro Y E π e i hi
    let j := fun y => (finProdFinEquiv (m:=N (π y)) (n:=d (π y)+1)).symm (i y)
    have a : NatFast E (fun y => (j y).1.val) := hi.div (e.nat c)
    have b : NatFast E (fun y => (j y).2.val) := hi.mod (e.nat c) fun _ => Nat.succ_pos _
    have w := h.width.pull e
    have r := (NatFast.const E 2).pow_below b w.short.tiny (w.short.pow 2) (fun _ => by decide)
      (fun y => Nat.le_of_lt_succ (j y).2.isLt)
    exact addr_fast w (h.left e (fun y => (j y).1) a)
      (h.right e (fun y => (j y).1) a) b (a.div r)
  · intro x i
    let z := (finProdFinEquiv (m:=N x) (n:=d x+1)).symm i
    exact bounded (h.range x z.1).1 (h.range x z.1).2 (Nat.le_of_lt_succ z.2.isLt)
      (node_lt z.1 _ (h.size x))

theorem Data.words (h : Data C N d f g) : NatFast C (words N d) :=
  Dict.size_fast h.input.count h.input.depth

end BOne.Interval
