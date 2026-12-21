import Word3.RawFields
import Word3.PanelCost

/-! Shared prefix of the high-precision branch. Word 9 contains the
base of the area in which the projection code is invoked. Its value
can be fixed after all compiler scratch spans have been counted. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Prepare
open Ram Rank.Deploy Probe.Axes

def blocks (m k n : ℕ) := k * Scale.outer m k n
def ell (p m k n : ℕ) := bitsPer p m (blocks m k n)
def footprint (p m k n : ℕ) := blocks m k n * ell p m k n
def per (p m k n : ℕ) := footprint p m k n * (2^ell p m k n + 1)

variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

structure Data (T : Routes.Kit κ p m k) (w : ℕ) where
  n : ℕ
  inst : Instance
  large : Scale.cutoff κ m k ≤ n
  ok : Admissible inst n κ w
  base : ℕ
  small : base ≤ n+2

namespace Data
variable (u : Data T w)

def copies := blocks m k u.n
def bits := ell p m k u.n
def cells := footprint p m k u.n
def whereAt := u.base+matrix rankOrder u.n u.inst
def endAt := u.whereAt+u.cells

theorem base_le : u.base ≤ u.whereAt := Nat.le_add_right ..

theorem local_end : u.base + scratch rankOrder u.n u.inst u.cells = u.endAt := by
  rw [scratch,←Nat.add_assoc];rfl

end Data

structure Start (u : Data T w) (D : Device) (y : Store) : Prop where
  tape : D.input = u.inst.tape u.n
  length : D.length = inputWords u.n
  space : u.endAt ≤ D.words
  base : y 9 = u.base

def ctx (T : Routes.Kit κ p m k) (w : ℕ) : Context (Data T w) where
  n := Data.n
  first := 10
  fence := Data.base
  ready := Start
  stable := fun h e => ⟨h.tape,h.length,h.space,(e 9 (.inl (by decide))).trans h.base⟩

theorem raw (T : Routes.Kit κ p m k) (w : ℕ) :
    Raw (ctx T w) Data.inst κ w :=
  ⟨fun u => u.ok,fun e => ⟨e.tape,e.length⟩⟩

theorem read_base (T : Routes.Kit κ p m k) (w : ℕ) : NatFast (ctx T w) Data.base :=
  NatFast.reg _ 9 (by decide : 9 < 10) (fun t => t.base)
    ⟨1,fun u => by rw [pow_one];exact u.small⟩

theorem read_blocks (T : Routes.Kit κ p m k) (w : ℕ) : Width (ctx T w) Data.copies :=
  (Width.outer T.cfg (raw T w).size).left k

theorem read_bits (T : Routes.Kit κ p m k) (w : ℕ) : Width (ctx T w) Data.bits :=
  (read_blocks T w).bitsPer (p:=p) (m:=m)

theorem read_cells (T : Routes.Kit κ p m k) (w : ℕ) : NatFast (ctx T w) Data.cells :=
  (read_blocks T w).read.mul (read_bits T w).read

theorem read_place (T : Routes.Kit κ p m k) (w : ℕ) : NatFast (ctx T w) Data.whereAt :=
  (read_base T w).add ((raw T w).offset rankOrder)

theorem free (T : Routes.Kit κ p m k) (w : ℕ) :
    Fill.Free (ctx T w) Data.whereAt Data.cells := by
  constructor
  · intro u D y h
    exact ⟨u.base_le,h.space⟩
  · intro u D y z h hw
    have hs : 9 < u.whereAt := by
      unfold Data.whereAt matrix output reps;omega
    exact ⟨h.tape,h.length,h.space,(hw _ (.inl hs)).trans h.base⟩

theorem schedule (T : Routes.Kit κ p m k) (w : ℕ) :
    Does (ctx T w) (fun u => per p m k u.n)
      (fun u D y z => Start u D z ∧ Fill.Frame (ctx T w) Data.whereAt Data.cells u y z ∧
       Schedule.Stored z u.whereAt (candidate T.block u.copies)) :=
  Schedule.write_matrix T.block.design (read_blocks T w) (read_bits T w) (read_place T w)
    (free T w)

end Word3.Prepare
