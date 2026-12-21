import Word3.Extra
import Word3.Load

/-! The finite binary test for the auxiliary array and its block power.
The chosen component reduces to the intended ordinary convolution prior
to any collision correction on the other components. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Post
open Orbit Offers Blocks
open scoped Classical

variable {G T H A J I : Type} [Fintype G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
variable [DecidableEq G] [DecidableEq H]
variable [AddCommGroup T] [AddCommGroup H] [AddCommGroup A] [AddCommGroup J]
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
variable {k : ℕ} {b : Block G T H (A × J) A k}

def active (L : Serial p b) :
    Relation (I → H) (I → Fin (repMax p k)) (I → A) (I → Value H A)
      (I → Label k) (I → Low T J) :=
  fun h o s a u d => ∀ i, feeds L (h i) (o i) (a i) (u i) (s i) (d i)

variable [Fintype I] [DecidableEq I]

omit [Fintype T] [AddCommGroup T] [DecidableEq I] in
theorem power_active (L : Serial p b) (h : I → H) (o : I → Fin (repMax p k))
    (a : I → A) (u : I → Value H A) (s : I → Label k) (d : I → Low T J) :
    aux (kernel L) h o a u s d = if active L h o s a u d then 1 else 0 := by
  unfold aux kernel active
  rw [Fintype.prod_boole]
  split_ifs <;> rfl

abbrev Data (I T H A J : Type) := I → Frame T H A J

def source (z : Data I T H A J) := fun i => req (z i)
def low (z : Data I T H A J) := fun i => dest (z i)
def second (z : Data I T H A J) := fun i => sndKey (z i)

def blockData (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
    (b : Block G T H (A × J) A k) (z : I → Mark G k) := fun i => localData p b (z i)

def heads (p : ℕ) [Fact p.Prime] [Module (ZMod p) H]
    (b : Block G T H (A × J) A k) (z : I → Mark G k) := fun i => headOf p b (z i)

def slots (L : Serial p b) (z : I → Mark G k) := fun i => serial L (z i)
def labels (b : Block G T H (A × J) A k) (z : I → Mark G k) := fun i => label b (z i)

omit [Fintype T] [AddCommGroup T] [Fintype I] [DecidableEq I] in
theorem unique (L : Serial p b) (z : I → Mark G k) (hz : ∀ i, provider p b (z i))
    (a : I → A) (u : I → Value H A) (d : I → Low T J) :
    active L (heads p b z) (slots L z) (labels b z) a u d ↔
      ((fun i => (source (blockData p b z) i).2),second (blockData p b z),low (blockData p b z))
      = (a,u,d) := by
  unfold active heads slots labels
  simp only [decode_one L _ (hz _),atom,source,second,low,blockData,Prod.mk.injEq,
    funext_iff,forall_and]

variable {Y : Type} [Fintype Y] [AddCommGroup Y] [DecidableEq Y]
variable [DecidableEq J] [DecidableEq T] [DecidableEq A]

def leftBank (x : (I → Value H A) → (I → Low T J) → Y → ℤ) (r : Data I T H A J)
    (h : I → H) (a : I → A) (d : I → Low T J) :=
  x ((fun i => (h i,a i))+source r) (d + low r)

def rightBank (y : (I → Value H A) → (I → Low T J) → Y → ℤ) (r : Data I T H A J)
    (u : I → Value H A) := y (-(u+second r))

omit [Fintype I] [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H] [DecidableEq I]
    [DecidableEq J] [DecidableEq T] [DecidableEq A] in
theorem source_linear (z r : Data I T H A J) :
    source (z+r) = source z + source r := by
  funext i
  exact req_add _ _

omit [DecidableEq A] in
theorem exact_item (L : Serial p b) (z : I → Mark G k) (hz : ∀ i, provider p b (z i))
    (r : Data I T H A J) (x y : (I → Value H A) → (I → Low T J) → Y → ℤ)
    (w : Y) :
    line (active L (heads p b z) (slots L z) (labels b z)) (leftBank x r (heads p b z))
      (rightBank y r) w =
    slot (x (source (blockData p b z + r))) (y (-second (blockData p b z + r)))
      (low (blockData p b z + r)) w := by
  rw [only _ _ _ _ _ _ _ (unique L z hz)]
  have he : (fun i => (heads p b z i,(source (blockData p b z) i).2)) =
      source (blockData p b z) := by
    funext i
    exact Prod.ext (req_header p b (z i)).symm rfl
  unfold leftBank rightBank
  rw [he,source_linear]
  exact shifted (x (source (blockData p b z) + source r))
    (y (-(second (blockData p b z)+second r))) (low (blockData p b z)) (low r) w

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq A] in
theorem correct (L : Serial p b) (z : I → Mark G k) (hz : ∀ i, provider p b (z i))
    (r : Data I T H A J) (x : (I → Value H A) → (I → Low T J) → Y → ℤ)
    (y : X → (I → Value H A) → (I → Low T J) → Y → ℤ)
    (w : Y) (shift : X → I → Label k) (i : X) :
    let h := heads p b z
    let o := slots L z
    let s := labels b z
    let a := leftBank x r
    let u := fun v j => rightBank (y j) r v
    batch (active L) a u shift h o (s+shift i) w -
      extras (active L) a u shift h o s w i =
    slot (x (source (blockData p b z + r))) (y i (-second (blockData p b z + r)))
      (low (blockData p b z + r)) w := by
  intro h o s a u
  rw [separate]
  exact exact_item L z hz r x (y i) w

end Word3.Post
