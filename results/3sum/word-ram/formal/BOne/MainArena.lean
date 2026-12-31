import BOne.ArenaSize

/- Adapted from Word3/MainArena.lean in W1 for the B1 integer design. -/

/-! Calculated start addresses in the caller. The width proof includes
the physical ends of every reserved area. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}

variable (x : BOne.Setup.Data T w)

theorem two : 2 ≤ x.n := x.bound

theorem spare : 100*x.n*x.z ≤ unit x := by
  have hz : 100 ≤ x.z := (by decide : 100 ≤ 100000000).trans x.zbig
  have h := Nat.mul_le_mul_right x.z (Nat.mul_le_mul hz x.fitted.enough)
  have e : x.z*x.z^BOne.Dims.reserve*x.z = x.z^(BOne.Dims.reserve+2) := by
    rw [←pow_succ',←pow_succ]
  exact h.trans (e.le.trans (stretch x (by decide)))

theorem gap : 100*x.n ≤ unit x :=
  (Nat.le_mul_of_pos_right _ x.positive).trans (spare x)

theorem emit_room {K : ℕ} (hk : K ≤ x.n) :
    launch x + (K+width x+x.z^Physical.Task.reserved) ≤ 4*unit x := by
  have h := gap x
  have hn := two x
  have sw := narrow x
  have sq := smaller x
  unfold launch
  omega

theorem location_room {K : ℕ} (hk : K ≤ x.n) :
    origin x K + width x ≤ ptr x 4 := by
  have := emit_room x hk
  unfold origin ptr
  omega

theorem locations :
    weight x + x.inst.a + x.inst.b ≤ Setup.ranks x + launch x := by
  have := x.ok.lengthA
  have := x.ok.lengthB
  unfold weight ptr launch
  omega

theorem volume_small (h : Setup.tail x ≤ unit x) : volume x ≤ 11*unit x := by
  have := (Setup.ranks_le x).trans (Setup.coeff_le x)
  unfold volume ptr
  omega

theorem volume_word (h : Setup.tail x ≤ unit x) : volume x ≤ limit x.n 6 := by
  have hv : 11 ≤ (x.n+2)^4 := (by decide : 11 ≤ 2^4).trans
    (Nat.pow_le_pow_left (size_two x.n) _)
  exact (volume_small x h).trans (times_bound hv (word x))

theorem next_ptr {i j : ℕ} (h : i < j) : ptr x i+unit x ≤ ptr x j :=
  (succ x i).symm.le.trans (monotone x h)

theorem big_time : x.n ≤ cost x := (linear x).trans (time x)

theorem before_end (a : ℕ) (ha : a ≤ 10) : ptr x a ≤ volume x := monotone x ha

theorem map_end (h : colWords x ≤ unit x) :
    Columns.endAt (Bins.dim κ x.n) (Bins.capacity p) ≤ unit x ∧
    Word3.Zero.Low.Packet.requestCount (Bins.dim κ x.n) (Bins.capacity p)*width x ≤ unit x ∧
    2*width x ≤ unit x := by
  unfold colWords Columns.layout Columns.afterData Columns.afterReps at h
  omega

theorem column_place {s : ℕ} (h : colWords x ≤ unit x) (hs : volume x ≤ s) :
    Bins.Placement s (ptr x 4) (Bins.dim κ x.n) (Bins.capacity p)
      x.inst.c (width x) (ptr x 5) (ptr x 6) (ptr x 7) := by
  obtain ⟨m,c,t⟩ := map_end x h
  have z := (short x).trans (narrow x)
  have e₁ := next_ptr x (by decide : 4<5)
  have e₂ := next_ptr x (by decide : 5<6)
  have e₃ := next_ptr x (by decide : 6<7)
  have e₄ := (next_ptr x (by decide : 7<10)).trans hs
  constructor <;> first | omega | exact .inl (by omega)

end BOne.Main
