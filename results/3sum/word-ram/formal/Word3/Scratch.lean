import Word3.ArrayRun
import Word3.InitialMatrix

/-! A bank for each first-index map, two multiplicity maps and two
signed-weight maps. Each includes its record tape, including padding.
The ranker's specified relative header starts after the seven banks
and one target-to-representative array. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Setup
open Ram Source Trie Trie.Model Probe.Axes Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

def front (x : Prepare.Data T w) := 18+x.base
def digits (x : Prepare.Data T w) := depth κ x.n
def pitch (x : Prepare.Data T w) := 2*x.n + 3*(2+x.n*digits x)
def bank (i : ℕ) (x : Prepare.Data T w) := front x + i*pitch x
def table (i : ℕ) (x : Prepare.Data T w) := bank i x+2*x.n
def ranks (x : Prepare.Data T w) := bank 7 x + x.n
def coeff (x : Prepare.Data T w) := ranks x+matrix rankOrder x.n x.inst
def tail (x : Prepare.Data T w) := coeff x+x.cells

variable (x : Prepare.Data T w)

theorem bank_low (i : ℕ) : front x ≤ bank i x := Nat.le_add_right ..
theorem monotone {i j : ℕ} (h : i ≤ j) : bank i x ≤ bank j x :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem front_le : 18 ≤ front x := Nat.le_add_right ..
theorem bank_le : bank 7 x ≤ ranks x := Nat.le_add_right ..
theorem ranks_le : ranks x ≤ coeff x := Nat.le_add_right ..
theorem coeff_le : coeff x ≤ tail x := Nat.le_add_right ..
theorem front_tail : front x ≤ tail x :=
  (bank_low x 7).trans ((bank_le x).trans ((ranks_le x).trans (coeff_le x)))

theorem span_eq (i : ℕ) : Batch.span (table i x) x.n (digits x) = bank (i+1) x := by
  unfold table bank pitch Batch.span past edge;ring

theorem span_le (i : ℕ) {l : ℕ} (h : l ≤ x.n) :
    Batch.span (table i x) l (digits x) ≤ bank (i+1) x := by
  rw [←span_eq]
  unfold Batch.span past edge
  have := Nat.mul_le_mul_right (digits x) h
  omega

theorem tape_le (i : ℕ) : table i x ≤ bank (i+1) x := by
  rw [←span_eq];unfold Batch.span past edge;omega

structure Ports (x : Prepare.Data T w) (D : Device) (u : Store) : Prop where
  tape : D.input = x.inst.tape x.n
  length : D.length = inputWords x.n
  space : tail x ≤ D.words
  arg : u 17 = x.base

def source (T : Routes.Kit κ p m k) (w : ℕ) : Context (Prepare.Data T w) where
  n := Prepare.Data.n
  first := 18
  fence := front
  ready := Ports
  stable := fun h r => ⟨h.tape,h.length,h.space,(r _ (.inl (by decide : 17<18))).trans h.arg⟩

theorem raw (T : Routes.Kit κ p m k) (w : ℕ) :
    Raw (source T w) Prepare.Data.inst κ w :=
  ⟨fun x => x.ok,fun t => ⟨t.tape,t.length⟩⟩

theorem small (T : Routes.Kit κ p m k) (w : ℕ) : Reserved (source T w) 17 :=
  ⟨(by decide : 17 ≤ 18),fun h f => ⟨h.tape,h.length,h.space,
    (f _ le_rfl).trans h.arg⟩,fun {x _ _} h =>
    (Nat.le_succ 17).trans ((front_le x).trans ((front_tail x).trans h.space))⟩

theorem front_read (T : Routes.Kit κ p m k) (w : ℕ) :
    NatFast (source T w) front :=
  (NatFast.const _ 18).add
    (NatFast.reg (f:=Prepare.Data.base) _ 17 (by decide : 17 < 18) (fun h => h.arg)
      ⟨1,fun x => by rw [pow_one];exact x.small⟩)

theorem bank_read (T : Routes.Kit κ p m k) (w i : ℕ) :
    NatFast (source T w) (bank i) := by
  have h := (raw T w).size
  have d := depth_read κ h
  have q := ((NatFast.const _ 2).mul h).add ((NatFast.const _ 3).mul
    ((NatFast.const _ 2).add (h.mul d.read)))
  exact (front_read T w).add ((NatFast.const _ i).mul q)

theorem table_read (T : Routes.Kit κ p m k) (w i : ℕ) :
    NatFast (source T w) (table i) :=
  (bank_read T w i).add ((NatFast.const _ _).mul (raw T w).size)

theorem ranks_read (T : Routes.Kit κ p m k) (w : ℕ) :
    NatFast (source T w) ranks := (bank_read T w 7).add (raw T w).size

end Word3.Setup
