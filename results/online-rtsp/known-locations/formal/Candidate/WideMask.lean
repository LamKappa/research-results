import Candidate.BudgetInvoice
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
theorem classBound (h : ∀ a∈l,f a<radix) : grid l f<radix^l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih =>
    have k := h a (.head _)
    have m := Nat.mul_le_mul_left radix (ih (fun i h0 => h i (.tail _ h0)))
    rw [next,List.length_cons,Nat.pow_succ,Nat.mul_comm (radix^l.length)]
    rw [Nat.mul_succ] at m
    omega

theorem mask_low (x z k : Nat) :
    (x &&& (radix-1+radix^(k+1)*z))=
      x%radix+radix^(k+1)*((x/radix^(k+1)) &&& z) := by
  have a : radix-1<radix^(k+1) :=
    Nat.lt_of_lt_of_le (Nat.sub_lt digit_pos Nat.zero_lt_one)
      (show radix≤radix^(k+1) by
        have z := Nat.pow_le_pow_right digit_pos (show 1≤k+1 by omega)
        rw [Nat.pow_one] at z;exact z)
  have p : 0<radix^(k+1) := Nat.pow_pos digit_pos
  have t (u v : Nat) : (u &&& v)%radix^(k+1)=(u%radix^(k+1)) &&& (v%radix^(k+1)) := by
    rw [show radix=2^128 from rfl,←Nat.pow_mul,Nat.and_mod_two_pow]
  have h (u v : Nat) : (u &&& v)/radix^(k+1)=(u/radix^(k+1)) &&& (v/radix^(k+1)) := by
    rw [show radix=2^128 from rfl,←Nat.pow_mul,Nat.and_div_two_pow]
  have m (u : Nat) : (u &&& (radix-1))=u%radix := Nat.and_two_pow_sub_one_eq_mod _ 128
  have eq := Nat.mod_add_div (x &&& (radix-1+radix^(k+1)*z)) (radix^(k+1))
  rw [t,h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
    Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt a,Nat.zero_add,m,
    Nat.mod_mod_of_dvd _ (show radix∣radix^(k+1) from
      ⟨radix^k,by rw [Nat.pow_succ,Nat.mul_comm]⟩)] at eq
  exact eq.symm

theorem echo_low (s : j<k) (x y : Nat) :
    ((x+radix^k*y)/radix^j)%radix=(x/radix^j)%radix := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show j+1≤k from s)
  rw [e,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.pow_pos digit_pos),Nat.add_mul_mod_self_left]

theorem echo_high (s : x<radix^k) (j y : Nat) :
    ((x+radix^k*y)/radix^j)/radix^(k+1)=y/radix^(j+1) := by
  rw [Nat.div_div_eq_div_mul,←Nat.pow_add,show j+(k+1)=k+(j+1) by omega,
    Nat.pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.pow_pos digit_pos),
    Nat.div_eq_of_lt s,Nat.zero_add]

end OnlineRTSP.Deterministic.Columns

