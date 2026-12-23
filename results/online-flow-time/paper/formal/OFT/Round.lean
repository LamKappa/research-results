module

public import OFT.Rules

/-! Integer release times, lists and cutoffs for one normalized
round. X is job A and Y is job B in the table. -/
@[expose] public section

noncomputable section
namespace OFT
theorem NatTime.mul {x y : ℝ} (a : NatTime x) (b : NatTime y) : NatTime (x*y) := by
  obtain ⟨i,rfl⟩ := a;obtain ⟨j,rfl⟩ := b
  exact ⟨i*j,by simp⟩

namespace Pair
open Finset
inductive Role
  | X | Y | Z
  deriving DecidableEq, Inhabited
open Role

instance : Fintype Role := ⟨{X,Y,Z},by intro i;cases i <;> simp⟩

theorem role_sum (f : Role → ℝ) : ∑ i, f i = f X + f Y + f Z := by
  change ∑ i ∈ ({X,Y,Z} : Finset Role), f i = _
  simp [add_assoc]

@[simp] theorem role_card : Fintype.card Role = 3 := by
  change ({X,Y,Z} : Finset Role).card = _
  simp

def zSize (z : ℝ) (big : Bool) := if big then 2*z else z

structure Round where
  test : Test
  byLong : Bool
  bzLong : Bool

namespace Round
variable (b : Round)

def span := if b.byLong then b.test.c + zSize b.test.z b.bzLong
  else if b.bzLong then b.test.W else b.test.z
def dur := b.test.t + b.span

def start : Role → ℝ
  | X | Y => 0
  | Z => b.test.t

def amount : Role → ℝ
  | X => Xsize b.test.big
  | Y => Ysize b.byLong
  | Z => zSize b.test.z b.bzLong

theorem span_pos : 0 < b.span := by
  have he : 0 < b.test.W := b.test.full.1
  unfold span zSize;split_ifs <;> linarith [b.test.zp,b.test.nc.nn]

theorem span_max : b.span ≤ 2*b.test.z+b.test.c := by
  have hh : b.test.W < 2*b.test.z := b.test.full.2
  unfold span zSize;split_ifs <;> linarith [b.test.zp,b.test.nc.nn]

theorem duration : 0 < b.dur ∧ b.dur ≤ 386 :=
  ⟨add_pos_of_nonneg_of_pos b.test.nt.nn b.span_pos,by
    unfold dur;linarith [b.span_max,b.test.endpt]⟩

theorem nt : NatTime b.dur := by
  have hn : NatTime (Xsize b.test.big) := by
    unfold Xsize;split
    · exact ⟨235,by norm_num⟩
    · exact ⟨95,by norm_num⟩
  have hw : NatTime b.test.W :=
    (hn.add (show NatTime 100 from ⟨100,by norm_num⟩)).sub b.test.nt
      (sub_nonneg.mp b.test.full.1.le)
  apply b.test.nt.add
  unfold span zSize
  have h2 : NatTime (2*b.test.z) := (show NatTime 2 from ⟨2,by norm_num⟩).mul b.test.nz
  split_ifs <;> first | exact b.test.nc.add b.test.nz | exact b.test.nc.add h2 | exact hw | exact b.test.nz

theorem released (i : Role) : 0 ≤ b.start i ∧ b.start i < b.dur := by
  cases i with
  | X | Y => exact ⟨le_rfl,b.duration.1⟩
  | Z => exact ⟨b.test.nt.nn,lt_add_of_pos_right _ b.span_pos⟩

theorem cap : (∑ i, b.amount i) ≤ 621 := by
  rw [role_sum,amount,amount,amount]
  unfold Xsize Ysize zSize;split_ifs <;> linarith [b.test.zu]

def offer : Role → Offer
  | X => ⟨0,95,235,b.test.big,NatTime.zero,⟨95,by norm_num⟩,⟨235,by norm_num⟩,
      by norm_num,by norm_num,by norm_num⟩
  | Y => ⟨0,100,180,b.byLong,NatTime.zero,⟨100,by norm_num⟩,⟨180,by norm_num⟩,
      by norm_num,by norm_num,by norm_num⟩
  | Z => ⟨b.test.t,b.test.z,2*b.test.z,b.bzLong,b.test.nt,b.test.nz,
      (show NatTime 2 from ⟨2,by norm_num⟩).mul b.test.nz,b.test.zp,by linarith [b.test.zp],
      by linarith [b.test.zp]⟩

@[simp] theorem offer_r (i : Role) : (b.offer i).r = b.start i := by cases i <;> rfl
@[simp] theorem offer_p (i : Role) : (b.offer i).p = b.amount i := by cases i <;> rfl

theorem pos (i : Role) : 0 < b.amount i := (b.offer i).pn.trans_eq (b.offer_p _)

end Round

structure Zoom where
  T : ℝ
  s : ℝ
  nt : NatTime T
  ns : NatTime s
  pos : 0 < s

namespace Zoom
variable (f : Zoom)
def time (t : ℝ) := f.T + f.s*t
@[simp] theorem zero : f.time 0 = f.T := by simp [time]

theorem strict : StrictMono f.time :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h f.pos) _
theorem mono : Monotone f.time := f.strict.monotone
theorem natural {t : ℝ} (h : NatTime t) : NatTime (f.time t) := f.nt.add (f.ns.mul h)

def zoom (o : Offer) : Offer :=
  ⟨f.time o.r,f.s*o.a,f.s*o.b,o.long,f.natural o.nr,f.ns.mul o.na,f.ns.mul o.nb,
    mul_pos f.pos o.pos,mul_lt_mul_of_pos_left o.lt f.pos,
    by linarith [mul_le_mul_of_nonneg_left o.span f.pos.le]⟩

@[simp] theorem zoom_size (o : Offer) : (f.zoom o).p = f.s*o.p := by
  unfold Offer.p zoom;dsimp;split <;> rfl

end Zoom
end Pair
end OFT
