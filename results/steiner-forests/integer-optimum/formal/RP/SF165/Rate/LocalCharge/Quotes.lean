import RP.SF165.Rate.LocalCharge.Numbers
import RP.SF165.Ledger.Charter

/-! Each true normal claimant is evaluated once with the actual
single-versus-multiple flag. Only a single crossing draws an incremental
row fee or the unused half of a complementary wall. -/
namespace R65.Rate.LocalCharge
noncomputable section
open R67 R65.Ledger
variable {D : Type} {c : Ledger.Card D} {i j k : Mask D}
  {P : Plan} {s u x y z : ℚ} {b : Bool} {one : Prop}

structure Quote (c : Ledger.Card D) (P : Plan) (i : Mask D) (x : ℚ) : Prop where
  strong : c.strong i → target P ≤ x
  joint : c.joint i → target P-P.g1 ≤ x
  bridge : c.span i → target P+2*P.g2 ≤ x
  lone : c.limit i → target P+2*P.g1 ≤ x
  two : c.limit i → target P-P.g2 ≤ x

def extra (P : Plan) (s : ℚ) (c : Ledger.Card D) (i : Mask D) :=
  P.ell*(c.light i-1/2)+P.z*c.dark i+P.z*c.row i*s

theorem extra_wall (hp : Ledger.Limits P) (hs : 0 ≤ s) (h : c.limit i)
    (hl : 1/2 ≤ c.light i) (hr : 0 ≤ c.row i) : P.z/2 ≤ extra P s c i := by
  unfold extra
  linarith only [mul_le_mul_of_nonneg_left h.2 hp.z,
    mul_nonneg hp.ell (sub_nonneg.mpr hl),mul_nonneg (mul_nonneg hp.z hr) hs]

theorem Basic.quote (h : Basic P s b one u x) (hp : Ledger.Limits P) (hs : 0 ≤ s)
    (hl : 1/2 ≤ c.light i) (hd : 0 ≤ c.dark i) (hr : 0 ≤ c.row i)
    (hb : c.wall i → b=false) (hu : one → extra P s c i ≤ u) : Quote c P i x := by
  have gain (hx : 2/3 ≤ c.light i) : P.ell/6 ≤ P.ell*(c.light i-1/2) := by
    linarith only [mul_le_mul_of_nonneg_left hx hp.ell]
  have dark := mul_nonneg hp.z hd
  have row := mul_nonneg (mul_nonneg hp.z hr) hs
  have wall (h : c.limit i) (ho : one) := (extra_wall hp hs h hl hr).trans (hu ho)
  unfold extra at hu
  constructor
  · intro ht
    apply h.strong hp
    intro ho
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hp.z) hs
    linarith only [gain ht.1,dark,hu ho,hx]
  · intro ht
    apply h.joint
    intro ho
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hp.z) hs
    linarith only [gain ht.1,dark,hu ho,hx]
  · intro ht
    apply h.bridge
    intro ho
    linarith only [gain ht.1,mul_le_mul_of_nonneg_left ht.2 hp.z,row,hu ho]
  · exact fun ht => h.lone_wall (hb ht.1) (wall ht)
  exact fun ht => h.two_walls hp (hb ht.1) (wall ht)

theorem Quote.three (hx : Quote c P i x) (hy : Quote c P j y) (hz : Quote c P k z)
    (ht : c.triple i j k) : 2*P.half ≤ x+(y+z) := by
  rcases ht with h|h|h|h|h|h|h
  · linarith only [third P,hx.strong h.1,hy.strong h.2.1,hz.strong h.2.2]
  · linarith only [third P,hx.lone h.1,hy.joint h.2.1,hz.joint h.2.2]
  · linarith only [third P,hx.joint h.1,hy.lone h.2.1,hz.joint h.2.2]
  · linarith only [third P,hx.joint h.1,hy.joint h.2.1,hz.lone h.2.2]
  · linarith only [third P,hx.bridge h.1,hy.two h.2.1,hz.two h.2.2]
  · linarith only [third P,hx.two h.1,hy.bridge h.2.1,hz.two h.2.2]
  linarith only [third P,hx.two h.1,hy.two h.2.1,hz.bridge h.2.2]

end
end R65.Rate.LocalCharge
