import ST.Fan
import ST.Tax
namespace ST
open Local Deal KSum
noncomputable section

def band (k : ℕ) : Form := fun h _ => mean k h
def Fan.avg (w : Fan) (k) := value w.rows (band k)
def Fan.reg (w : Fan) (k) := value w.rows (original k 0)
def Fan.star (w : Fan) (k) := value w.rows (Local.star k 0)
def Fan.book (w : Fan) (u v : ℕ) := quote w.rows 0 u v
def Fan.discount (w : Fan) (u v : ℕ) := f (3+u+v) (w.book u v)

def premium (k n : ℕ) : ℝ := H (n+2+k) - H (n+1)

theorem unit_premium (n : ℕ) : (inv (n+2) : ℝ) = premium 0 n := by
  rw [premium,Nat.add_zero,H_succ]
  simp [inv];ring

theorem reg_price (w : Fan) (k) :
    w.reg k = (H (k+1)-1)*w.left.price +
      run w.left.on (premium k) + run w.right.on (premium 0) := by
  rw [Fan.reg,value_fan]
  have ne (n : ℕ) : n+2 ≠ 1 := by omega
  simp only [original,ne,ite_false,ite_true,show side 0=0 by rfl,show fstArm 0=0 by rfl,
    show sndArm 0=1 by rfl,show (1:ℕ)≠0 by decide,show (2:ℕ)≠0 by decide,
    show (3:ℕ)≠0 by decide,
    Rat.cast_zero,zero_mul,run_zero,unit_premium,Rat.cast_sub,Rat.cast_one,hm_cast,
    zero_add,add_zero]
  rfl

theorem star_price (w : Fan) (k) :
    w.star k = (H (k+2)-1)*w.left.price +
      run w.left.on (premium (k+1)) + w.right.price/2 := by
  rw [Fan.star,value_fan]
  have ne (n : ℕ) : n+2 ≠ 1 := by omega
  simp only [Local.star,ne,ite_false,ite_true,show side 0=0 by rfl,show fstArm 0=0 by rfl,
    show (1:ℕ)≠0 by decide,show (2:ℕ)≠0 by decide,show (3:ℕ)≠0 by decide,
    Rat.cast_zero,run_zero,Rat.cast_sub,Rat.cast_one,hm_cast,Rat.cast_div,Rat.cast_ofNat,
    add_zero]
  change (H (k+2)-1)*w.left.price + run w.left.on (premium (k+1)) + 1/2*w.right.price = _
  ring

theorem Fan.invariant (w : Fan) (k i : ℕ) (hi : i<8) :
    (w.orient i).avg k = w.avg k := twist_value w (band k) i hi

theorem Fan.offer_reg {w : Fan} (ok : w.Good) (k i : ℕ) (hi : i<8) :
    value w.rows (offer k i) = w.avg k - (w.orient i).reg k := by
  have t := (compose_bound hi hi).2
  have m : perm i 0 = i := t
  have e : value w.rows (offer k i) = value (w.orient i).rows (offer k 0) := by
    rw [twist_value _ _ _ hi]
    refine value_congr _ fun x hx => ?_
    rw [twist,reoffer _ _ _ _ _ hi (by decide) (w.sane ok x hx).2.1,m]
  rw [e,show offer k 0 = fun h s => band k h s - original k 0 h s by rfl,value_sub]
  exact congrArg (· - (w.orient i).reg k) (w.invariant k i hi)

theorem Fan.offer_star {w : Fan} (ok : w.Good) (k j : ℕ) (hj : 8 ≤ j) (hi : j<12) :
    value w.rows (offer k j) = w.avg k - (w.orient (2*(j-8))).star k := by
  let i := 2*(j-8)
  have h : i<8 := by unfold i;omega
  have t := (compose_bound h h).2
  have m : perm i 8 = j := by
    change 8 + compose i 0 / 2 = j
    rw [t];unfold i;omega
  have e : value w.rows (offer k j) = value (w.orient i).rows (offer k 8) := by
    rw [twist_value _ _ _ h]
    refine value_congr _ fun x hx => ?_
    rw [twist,reoffer _ _ _ _ _ h (by decide) (w.sane ok x hx).2.1,m]
  rw [e,show offer k 8 = fun h s => band k h s - Local.star k 0 h s by rfl,value_sub]
  exact congrArg (· - (w.orient i).star k) (w.invariant k i h)

theorem report_twist (i u v h s : ℕ) (hi : i<8) (hs : s<slotCount h) (fld : Field) :
    twist i (report 0 u v fld) h s = report i u v fld h s := by
  have q := orient_ok i 0 s hi (by decide) (by unfold slotCount at hs;split at hs <;> omega)
  rw [test,decide_eq_true_eq,(compose_bound hi hi).2] at q
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := q
  by_cases t : h=1
  · subst h
    cases fld <;> simp only [twist,remap,ite_true,report,fee,deep,show ¬2≤1 by decide,
      false_and,ite_false,ne_eq,h1 hs]
  cases fld <;> simp only [twist,remap,t,ite_false,report,fee,deep,false_and,h2,h3,h4,h5]

theorem Fan.report_eq {w : Fan} (ok : w.Good) (i u v : ℕ) (hi : i<8) :
    (w.orient i).book u v = quote w.rows i u v := by
  funext fld
  rw [book,quote,quote,twist_value _ _ _ hi]
  exact value_congr _ fun e he => report_twist _ _ _ _ _ hi (w.sane ok e he).2.1 fld

theorem Fan.discount_empty {w : Fan} (ok : w.Good) (e : w.left.on = []) (u v : ℕ) :
    w.discount u v = 0 := by
  have t : g (w.book u v) = 0 := by
    rw [g,book,quote,quote,value_fan,value_fan]
    have z (n : ℕ) : 2 ≤ n+2 := by omega
    simp [e,report,deep,fstArm,side,run_zero,run]
  have hn : 0 ≤ w.book u v .tax → w.discount u v = 0 := by
    intro a
    exact le_antisymm (max_le le_rfl ((min_le_left ..).trans
      (div_nonpos_of_nonpos_of_nonneg (by rw [t];linarith) (by positivity)))) (f_nn ..)
  apply hn
  rw [book,quote]
  rw [←observe_eq w.rows (Fan.sane ok)]
  refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ((observe w.rows (Fan.sane ok)).free i hi)
  rw [report,fee]
  split
  · exact_mod_cast tax_nn ..
  simp
end
end ST
