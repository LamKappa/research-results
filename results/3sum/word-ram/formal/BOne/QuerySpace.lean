import BOne.LayerBound

/-! Reserve one full result vector per fixed triple of layers. The
extra cutoff depends only on the prime and the fixed minor order. The
working band is reused after each vector has been written. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8400
namespace BOne.Window
open Word3 Word3.Ram

abbrev Depth (p : ℕ) := p^Size.order
abbrev Triple (p : ℕ) := Fin (Depth p) × Fin (Depth p) × Fin (Depth p)
def layers (p : ℕ) := Fintype.card (Triple p)
def serial {p : ℕ} (a : Triple p) : Fin (layers p) := Fintype.equivFin _ a
def minimum (p : ℕ) := (layers p)^Seven.unit

variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}

namespace Board
variable (b : Board T w U cut)
def queries := Emitter.card p m b.r.depth
def port (i : Triple p) (b : Board T w U cut) := b.endAt + (serial i).val*b.queries
def low := b.endAt + layers p*b.queries
def freeSize := b.r.z^(Seven.memBits+3)

theorem cost_rows : b.queries ≤ b.r.z^Seven.memBits := Emitter.size

theorem fits_all (h : minimum p ≤ cut) :
    b.low + b.freeSize ≤ b.K+b.r.area := by
  have hz : 4 ≤ b.r.z := (by decide : 4 ≤ 100000000).trans b.r.x.ready.size.zbig
  have hl : layers p ≤ b.r.z :=
    (Nat.pow_le_pow_iff_left (by decide : Seven.unit ≠ 0)).mp
      ((h.trans b.large).trans b.r.pay)
  have hq : layers p*b.queries ≤ b.r.z^(Seven.memBits+1) :=
    (Nat.mul_le_mul hl b.cost_rows).trans_eq (pow_succ' _ _).symm
  have hv : b.endAt ≤ b.K+b.r.z^(Seven.memBits+1) := by
    unfold endAt;rw [Nat.add_assoc];exact Nat.add_le_add_left b.slots _
  have t : b.r.z^(Seven.memBits+1) ≤ b.freeSize :=
    Nat.pow_le_pow_right (by omega) (by decide : Seven.memBits+1 ≤ Seven.memBits+3)
  have he : 4*b.freeSize ≤ b.r.area :=
    (Nat.mul_le_mul_right _ hz).trans_eq (pow_succ' _ _).symm
  unfold low
  omega

theorem port_le (i : Triple p) : port i b + b.queries ≤ b.low := by
  have h := Nat.mul_le_mul_right b.queries (serial i).isLt
  rw [Nat.succ_mul] at h
  unfold port low;omega

theorem after_bank (i : Triple p) (s : Side) : bank s b+b.r.bins ≤ port i b :=
  (b.segment s).2.trans (Nat.le_add_right ..)

theorem apart {i j : Triple p} (h : i ≠ j) :
    port i b+b.queries ≤ port j b ∨ port j b+b.queries ≤ port i b := by
  have hne : (serial i).val ≠ (serial j).val :=
    fun w => h ((Fintype.equivFin _).injective (Fin.ext w))
  have aux (x y : Triple p) (e : (serial x).val < (serial y).val) :
      port x b+b.queries ≤ port y b := by
    have m := Nat.mul_le_mul_right b.queries e
    rw [Nat.succ_mul] at m
    unfold port;omega
  exact (lt_or_gt_of_ne hne).imp (aux i j) (aux j i)

local notation "C" => ctx T w U cut

theorem queries_fast : NatFast C queries :=
  repeatCount.capacity (Emitter.arity p m)

theorem port_fast (i : Triple p) : NatFast C (port i) :=
  end_fast.add ((NatFast.const _ (serial i).val).mul queries_fast)

theorem low_fast : NatFast C low :=
  end_fast.add ((NatFast.const _ (layers p)).mul queries_fast)

def data (i : Triple p) (b : Board T w U cut) :=
  b.r.layer i.1.val i.2.1.val i.2.2.val

def stored (b : Board T w U cut) (i : Triple p) (y : Store) :=
  Fill.Installed y (port i b) (Emitter.raw (data i b))

theorem ready_data (i : Triple p) :
    Emitter.Readable (Grid T w U cut) p m (fun v => v.r.depth) (data i) :=
  Emitter.packed .. 

end Board
end BOne.Window
