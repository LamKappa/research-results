import BOne.PageLayers

/-! Concrete nonoverlapping storage for all three primary tables.
Leave the full output pitch at the front of the local page. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 8192
namespace BOne.Window
open Word3 Word3.Ram
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

def Side.number : Side → ℕ
  | .lhs => 0
  | .rhs => 1
  | .dst => 2

theorem Side.before_three (s : Side) : s.number < 3 := by cases s <;> decide

namespace Board
variable (b : Board T w U cut) (s : Side)
local notation "C" => ctx T w U cut

def bank (s : Side) (b : Board T w U cut) := b.K+b.r.rows + s.number*b.r.bins
def endAt := b.K+b.r.rows + 3*b.r.bins
def chunks := b.r.z^(Seven.memBits+2)

theorem slots : b.r.rows + 3*b.r.bins ≤ b.r.z^(Seven.memBits+1) := by
  have h := b.r.entries
  have z : 4 ≤ b.r.z := (by decide : 4 ≤ 100000000).trans b.r.x.ready.size.zbig
  have x : b.r.bins ≤ b.r.z^Seven.memBits :=
    b.r.size.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt b.r.x.positive) (by decide))
  rw [pow_succ']
  exact (by omega : b.r.rows+3*b.r.bins ≤ 4*b.r.z^Seven.memBits).trans
    (Nat.mul_le_mul_right _ z)

theorem segment :
    b.K+b.r.rows ≤ bank s b ∧ bank s b+b.r.bins ≤ b.endAt := by
  have e := Nat.mul_le_mul_right b.r.bins s.before_three
  unfold bank endAt
  rw [Nat.succ_mul] at e
  omega

theorem before {s t : Side} (h : s.number < t.number) :
    bank s b + b.r.bins ≤ bank t b := by
  have e := Nat.mul_le_mul_right b.r.bins h
  rw [Nat.succ_mul] at e
  unfold bank;omega

theorem room : b.endAt + b.chunks ≤ b.K + b.r.area := by
  have z : 2 ≤ b.r.z := b.r.x.positive
  have e : b.r.z^(Seven.memBits+1) ≤ b.chunks :=
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt z) (by decide : Seven.memBits+1 ≤ Seven.memBits+2)
  have h : 2*b.chunks ≤ b.r.area :=
    (Nat.mul_le_mul_right _ z).trans ((pow_succ' _ _).symm.le.trans
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt z)
        (by decide : Seven.memBits+2+1 ≤ Physical.Task.reserved)))
  have g := b.slots
  unfold endAt
  omega

theorem base_fast : NatFast C (fun b => b.K) := start_word (C).self
theorem height : Width C (fun b => b.r.j.h) :=
  (repeatCount (T:=T) (w:=w) (cut:=cut) (U:=U)).left (Seven.highBits*m)
theorem rows_fast : NatFast C (fun b => b.r.rows) :=
  countC.mul (height.capacity p)
theorem bank_fast : NatFast C (bank s) :=
  (base_fast.add rows_fast).add ((NatFast.const _ _).mul bins_fast)
theorem end_fast : NatFast C endAt :=
  (base_fast.add rows_fast).add ((NatFast.const _ _).mul bins_fast)

structure Filled (i : ℕ) (b : Board T w U cut) (D : Device) (y : Store) : Prop where
  enter : b.Ready D y
  contents : ∀ s : Side, s.number < i → Fill.Installed y (bank s b) (s.buffer b.r)

def state (T : Setup.Rig κ p m k) (w U cut i : ℕ) : Context (Board T w U cut) where
  n b := b.r.n
  first := 1
  fence := K
  ready := Filled i
  stable := by
    intro b D m y h f
    refine ⟨(ctx T w U cut).stable h.enter f,?_⟩
    intro s a j
    have l := (b.segment s).1
    exact (f _ (.inr (by omega))).trans (h.contents s a j)

theorem back (i : ℕ) : Embeds (state T w U cut i) C id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun q => q.enter⟩

theorem free : Fill.Free (state T w U cut s.number) (bank s) (fun b => b.r.bins) := by
  constructor
  · intro b D y h
    have q := b.segment s
    exact ⟨(Nat.le_add_right ..).trans q.1,q.2.trans
      ((Nat.le_add_right ..).trans (b.room.trans h.enter.space))⟩
  · intro b D y z h f
    have l := (b.segment s).1
    refine ⟨⟨h.enter.source,h.enter.len,h.enter.space,?_⟩,?_⟩
    · exact (f _ (.inl (by have := b.lo;omega))).trans h.enter.sizeWord
    · intro t ht j
      exact (f _ (.inl ((Nat.add_lt_add_left j.isLt _).trans_le (b.before ht)))).trans
        (h.contents t ht j)

end Board
end BOne.Window
