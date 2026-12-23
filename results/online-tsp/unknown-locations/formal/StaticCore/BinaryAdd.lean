import StaticCore.Ripple
namespace OnlineRTSP.Bit
open Stack

def padding (a b : Nat) := true :: (binary a ++ binary b)
def result (neg : Bool) (a b : Nat) := ripple neg a b (padding a b).length

theorem enough (a b : Nat) : a+b<2^(padding a b).length := by
  have u := Nat.lt_of_lt_of_le (binary_lt a) (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right (binary a).length (binary b).length))
  have v := Nat.lt_of_lt_of_le (binary_lt b) (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_left (binary b).length (binary a).length))
  simp only [padding,List.length_cons,List.length_append,Nat.pow_succ]
  omega

theorem plus_value (a b : Nat) : back (result false a b).2.2.2=a+b := by
  have h := enough a b
  change back (ripple false a b (padding a b).length).2.2.2=a+b
  have m := ripple_add a b (padding a b).length
  dsimp only at m
  generalize ripple false a b (padding a b).length=z at m ⊢
  by_cases e : z.1+z.2.1+z.2.2.1.toNat=0
  · rw [e,Nat.mul_zero,Nat.add_zero] at m;exact m
  · have o := Nat.le_mul_of_pos_right (2^(padding a b).length) (Nat.pos_of_ne_zero e)
    omega

theorem minus_value (a b : Nat) :
    let z := result true a b
    z.2.2.1=decide (a<b) ∧ (if z.2.2.1 then 0 else back z.2.2.2)=a-b := by
  let k := (padding a b).length
  have h : a+b<2^k := enough a b
  have p := stats true a b k
  have m := ripple_sub a b k
  have b' := unLittle_fits (ripple true a b k).2.2.2.reverse
  dsimp only at p m
  rw [p.1,p.2.1,Nat.div_eq_of_lt (by omega : a<2^k),Nat.div_eq_of_lt (by omega : b<2^k),
    Nat.mul_zero,Nat.add_zero,Nat.zero_add] at m
  rw [List.length_reverse,p.2.2] at b'
  change back (ripple true a b k).2.2.2 < 2^k at b'
  change (ripple true a b k).2.2.1=_ ∧ (if (ripple true a b k).2.2.1 then 0 else
    back (ripple true a b k).2.2.2)=_
  cases t : (ripple true a b k).2.2.1 <;> rw [t] at m
  · rw [Bool.toNat_false,Nat.mul_zero] at m
    rw [decide_eq_false (by omega)];simp;omega
  · rw [Bool.toNat_true,Nat.mul_one] at m
    rw [decide_eq_true (by omega)];simp;omega

theorem ripple_width (neg : Bool) (a b k : Nat) :
    width (ripple neg a b k) ≤ 4*(digits a+digits b+k)+9 := by
  let v := ripple neg a b k
  have p := stats neg a b k
  dsimp only at p
  have u := digits_mono (Nat.div_le_self a (2^k))
  have w := digits_mono (Nat.div_le_self b (2^k))
  have m := (width_bits_nat v.2.2.2).2
  have := width_bool v.2.2.1
  have := (width_nat v.1).2;have := (width_nat v.2.1).2
  change width (v.1,v.2.1,v.2.2.1,v.2.2.2) ≤ _
  simp only [width_pair]
  have r : v.1=a/2^k := p.1
  have q : v.2.1=b/2^k := p.2.1
  have s : v.2.2.2.length=k := p.2.2
  rw [←r] at u;rw [←q] at w
  omega

variable {I : Type} {N : I → Nat} {s : I → Expr} {a b : I → Nat}

theorem Ready.pulse {v : I → Register} (h : Ready N s v) (neg : Bool) :
    Ready N s (fun i => Bit.pulse neg (v i)) := by
  have x := h.fst.parity
  have y := h.snd.fst.parity
  have c := h.snd.snd.fst
  have u := (h.const neg).xor x
  have k := ((u.and y).or (u.and c)).or (y.and c)
  exact h.fst.half.pair (h.snd.fst.half.pair (k.pair (((x.xor y).xor c).cons h.snd.snd.snd)))

theorem Ready.result (h : Ready N s a) (g : Ready N s b) (neg : Bool) :
    Ready N s (fun i => Bit.result neg (a i) (b i)) := by
  have l := (h.const true).cons (h.binary.append g.binary)
  have base := h.pair (g.pair ((h.const false).pair (h.nil Bool)))
  have size := ((Bounded.const N 4).times ((h.digits.plus g.digits).plus l.lengthBound)).plus
    (Bounded.const N 9)
  exact l.repeatN base (fun _ => Bit.pulse neg) size
    (fun i k m => Nat.le_trans (ripple_width neg (a i) (b i) k)
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left m _)) (Nat.le_refl _)))
    (fun _ _ r _ => r.pulse neg)

theorem Ready.add (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => a i+b i) :=
  (h.result g false).snd.snd.snd.rev.unLittle.same (fun i => plus_value (a i) (b i))

theorem Ready.lt (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => decide (a i<b i)) :=
  (h.result g true).snd.snd.fst.same (fun i => (minus_value (a i) (b i)).1)

theorem Ready.sub (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => a i-b i) := by
  have v := (h.result g true).snd.snd
  exact (v.fst.ite (h.const 0) v.snd.rev.unLittle).same (fun i => (minus_value (a i) (b i)).2)

theorem Ready.le (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => decide (a i≤b i)) :=
  (g.lt h).not.same (fun i => by by_cases e : b i < a i <;> simp [e,Nat.not_le.mpr,Nat.le_of_not_lt] <;> grind)

theorem Ready.eq (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => decide (a i=b i)) :=
  (h.sub g).zero.and (g.sub h).zero |>.same (fun i => by
    apply Bool.eq_iff_iff.mpr;simp only [Bool.and_eq_true,decide_eq_true_eq];omega)

end OnlineRTSP.Bit
