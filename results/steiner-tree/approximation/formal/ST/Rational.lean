import ST.Seed
/-! The rated amount is evaluated afresh from rational lengths.
Only constants of an item and the current length table are read. -/
namespace ST
open Local Deal KSum

namespace Money
def discount (d : ℕ) (v : Field → ℚ) : ℚ :=
  let a := v .p / 2 + v .q
  let gain := v .l' - v .l
  let right := v .r' - v .r
  let slide := (v .p-v .q)/2 + v .l' - v .z
  let xval := a+v .r'-v .x'
  let n := a+v .l'-v .u'
  let other := gain+v .r'-v .u'
  max 0 (min ((gain-v .tax)*(1/(d:ℚ)))
    (min ((slide-v .tax)*(1/((d:ℚ)+1)))
      (min ((xval-v .tax)*(1/(d:ℚ)))
        (min ((n+right-v .tax)*(1/(d:ℚ)))
          ((max n other-v .tax)*(1/(d:ℚ)))))))

theorem discount_eq (d : ℕ) (v : Field → ℚ) :
    (discount d v : ℝ) = f d (fun fld => (v fld:ℝ)) := by
  unfold discount f low Deal.gr slip M N alt g alpha
  simp only [Rat.cast_max,Rat.cast_zero,Rat.cast_min,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_inv,Rat.cast_one,Rat.cast_natCast,Rat.cast_add,Rat.cast_ofNat,
    div_eq_mul_inv,one_mul]

end Money
variable {Q : Type} [DecidableEq Q]
namespace Item

def bookQ (x : Item Q) (a : Q → ℚ) (k : Q) (fld : Field) : ℚ :=
  let m := x.group.spec k
  ∑ r ∈ m.area, Lane.unit m.d (pop x.sheet x.current r) (m.floor r) (m.lane r) fld * a r

def pay (x : Item Q) (a : Q → ℚ) : ℚ := ∑ i ∈ activeRows x.sheet x.current, a i

def rating (x : Item Q) (a : Q → ℚ) : ℚ :=
  (∑ i ∈ x.sheet.rows, hm (pop x.sheet x.current i) * a i) -
  ∑ k ∈ x.group.live, Money.discount (x.group.spec k).d (x.bookQ a k)

omit [DecidableEq Q] in
theorem book_cast (x : Item Q) (a : Q → ℚ) (k : Q) (fld : Field) :
    (x.bookQ a k fld:ℝ) = (x.group.spec k).entries x.sheet x.current (fun i => (a i:ℝ)) fld := by
  simp only [bookQ,Mode.entries,many,Lane.record,Rat.cast_sum,Rat.cast_mul]

omit [DecidableEq Q] in
theorem pay_cast (x : Item Q) (a : Q → ℚ) :
    (x.pay a : ℝ) = billed x.sheet x.current (fun i => (a i:ℝ)) := by
  rw [pay,Rat.cast_sum,active_bill]

omit [DecidableEq Q] in
theorem rating_cast (x : Item Q) (a : Q → ℚ) :
    (x.rating a:ℝ) =
      ST.potential x.sheet x.current x.group (fun i => (a i:ℝ)) := by
  simp only [rating,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul,hm_cast,
    Money.discount_eq,book_cast,ST.potential,gross,Mode.cutback]

theorem pays (x : Item Q) (ok : x.OK) {a : Q → ℚ} (h : ∀ i, 0 ≤ a i) :
    0 ≤ (x.pay a:ℝ) ∧ (x.pay a:ℝ) ≤ (x.rating a:ℝ) := by
  have n : ∀ i ∈ x.sheet.rows, 0 ≤ (a i:ℝ) := fun i _ => Rat.cast_nonneg.mpr (h i)
  rw [pay_cast,rating_cast]
  exact ⟨bills_nn _ _ n,bills ok.valid n⟩
end Item
end ST
