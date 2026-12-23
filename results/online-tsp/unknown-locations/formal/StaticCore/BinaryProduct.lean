import StaticCore.BinaryAdd

namespace OnlineRTSP.Bit
open Stack
variable {B I : Type}

theorem fold_binary (F : B → Bool → B) (H : Nat → B)
    (p : ∀ n b, F (H n) b=H (grow n b)) (l : Bits) :
    l.foldl F (H 0)=H (back l) := by
  suffices r : ∀ v : Bits, v.reverse.foldl F (H 0)=H (unLittle v) by
    simpa only [List.reverse_reverse,back] using r l.reverse
  intro v
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,p];rfl

theorem back_digits (l : Bits) : digits (back l) ≤ l.length+1 := by
  apply digits_bound _ (by omega)
  have h := unLittle_fits l.reverse
  rw [List.length_reverse] at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

variable [Codec B] {N : I → Nat} {s : I → Expr} {a b : I → Nat}

theorem Ready.onBits (data : Ready N s a) (F : I → B → Bool → B) (H : I → Nat → B)
    (shift : ∀ i n bit, F i (H i n) bit=H i (Bit.grow n bit))
    (init : Ready N s (fun i => H i 0))
    {m : I → Nat} (bound : Bounded N m)
    (small : ∀ i t, OnlineRTSP.digits t ≤ OnlineRTSP.digits (a i)+1 → width (H i t) ≤ m i)
    (step : ∀ {J : Type} {z : J → Expr} (p : J → I) (v : J → B) (u : J → Bool),
       Ready (fun j => N (p j)) z v →
       Ready (fun j => N (p j)) z u →
       Ready (fun j => N (p j)) z (fun j => s (p j)) →
       Ready (fun j => N (p j)) z (fun j => F (p j) (v j) (u j))) :
    Ready N s (fun i => H i (a i)) := by
  have short : SmallSteps N (fun i => (Bit.binary (a i)).reverse) (fun i => H i 0) F := by
    apply (bound.reindex AtStep.i).le
    intro j
    have e := congrArg List.length j.eq
    simp only [List.length_reverse,List.length_append,List.length_cons] at e
    have := (binary_length (a j.i)).1
    have := back_digits j.prev
    rw [AtStep.acc,fold_binary (F j.i) (H j.i) (shift j.i)]
    exact small _ _ (by omega)
  have r := data.binary.rev.foldWith init short (fun u v q => step AtStep.i _ _ v u q)
  exact r.same (fun i => by rw [fold_binary (F i) (H i) (shift i),back,List.reverse_reverse,binary_correct])

def mulStep (b t : Nat) (u : Bool) := 2*t+(if u then b else 0)

theorem shift_times (b n : Nat) (d : Bool) :
    mulStep b (n*b) d=grow n d*b := by
  rw [mulStep,grow,Nat.add_mul,Nat.mul_assoc];cases d <;> simp [Nat.add_comm]

theorem Ready.mul (h : Ready N s a) (g : Ready N s b) : Ready N s (fun i => a i*b i) := by
  have m := ((Bounded.const N 4).times ((h.digits.plus (Bounded.const N 1)).plus g.digits)).plus
    (Bounded.const N 1)
  apply h.onBits (fun i => mulStep (b i)) (fun i t => t*b i) (fun i => shift_times (b i)) _ m
  · intro i t r
    exact Nat.le_trans (width_nat _).2 (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.le_trans (digits_prod _ _) (Nat.add_le_add r (Nat.le_refl _)))) (Nat.le_refl _))
  · intro J z p v u hv hu hi
    have e := (g.reindex p).after hi
    exact ((hv.add hv).add (hu.ite e (e.const 0))).same (fun j => by simp [mulStep,Nat.two_mul])
  · exact (h.const 0).same (fun _ => (Nat.zero_mul _).symm)

end OnlineRTSP.Bit
