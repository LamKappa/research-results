import BOne.SpectralCap

/-! Three independent wires to one auxiliary site. The homogeneous
storage of the semiring is just an envelope. Each active leg reads
only its own coordinate, including when an original type is empty. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
open scoped Classical
namespace BOne.Cap
open OAI.LinearAlgebra.MatrixExponent Spectral Word3.Format
variable {X Y Z F : Type} [Field F] {a b c : ℕ}

abbrev Box (a b c : ℕ) := (Fin a × Fin b) × Fin c

def ports (a b c : ℕ) : Sites → Box a b c → Box a b c :=
  combine (combine (Raw.port (two 0)) (Raw.port (two 1))) (Raw.port (two 2))

def star (F : Type) [Field F] (a b c : ℕ) :=
  Tensor.wire F (main 0) aux a * Tensor.wire F (main 1) aux b *
    Tensor.wire F (main 2) aux c

theorem ports_star : Tensor.signals F (ports a b c) = star F a b c := by
  unfold ports
  rw [combine_mul,combine_mul]
  rfl

def table (u : Box a b c → F) (x : Fin 3 → Box a b c) : F :=
  u (((x 0).1.1, (x 1).1.2), (x 2).2)

def indicator (F : Type) [Field F] (i : Fin 3) (x y : Box a b c) : F :=
  ![if x.1.1=y.1.1 then 1 else 0,if x.1.2=y.1.2 then 1 else 0,
    if x.2=y.2 then 1 else 0] i

theorem table_le (u : Box a b c → F) :
    Tensor.pad Unit (Tensor.array (table u)) ≤ star F a b c := by
  rw [←ports_star]
  refine recognize _ _ (indicator F) u ?_
  intro x
  simp [Fin.prod_univ_succ, indicator, ports, table, combine, Raw.port, main,
    two, aux, Fintype.sum_prod_type, ite_mul, mul_ite]

theorem expand (T : Coeff F X Y Z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (i : X ↪ Fin a) (j : Y ↪ Fin b)
    (k : Z ↪ Fin c) : ∃ u : Box a b c → F, Nonempty (Realizes T (table u)) := by
  let e : (X × Y) × Z → Box a b c := fun v => ((i v.1.1,j v.1.2),k v.2)
  have inj : Function.Injective e := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩
    simp [e]
  let t := fun v : (X × Y) × Z => T v.1.1 v.1.2 v.2
  refine ⟨Function.extend e t 0,⟨⟨fun x => ((i x,⟨0,hb⟩),⟨0,hc⟩),
    fun y => ((⟨0,ha⟩,j y),⟨0,hc⟩),fun z => ((⟨0,ha⟩,⟨0,hb⟩),k z),?_⟩⟩⟩
  intro x y z
  exact (inj.extend_apply t 0 ((x,y),z)).symm

end BOne.Cap
