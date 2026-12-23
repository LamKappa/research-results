import StaticCore.BinaryProduct
namespace OnlineRTSP.Bit
open Stack

def divStep (b : Nat) (state : Nat × Nat) (u : Bool) :=
  let test := grow state.2 u
  let large := (!decide (b=0)) && decide (b≤test)
  (grow state.1 large, if large then test-b else test)

theorem shift_div (b n : Nat) (d : Bool) :
    divStep b (n/b,n%b) d=(grow n d / b, grow n d % b) := by
  by_cases z : b=0
  · subst b;simp [divStep,grow]
  have r := Nat.mod_lt n (Nat.pos_of_ne_zero z)
  have e := Nat.mod_add_div n b
  have q : grow (n%b) d < 2*b := by unfold grow;split <;> omega
  have k : grow n d=grow (n%b) d+b*(2*(n/b)) := by
    unfold grow;rw [Nat.mul_left_comm b 2];omega
  simp only [divStep,z,decide_false,Bool.not_false,Bool.true_and]
  by_cases t : b ≤ grow (n%b) d
  · rw [decide_eq_true t,ite_eq_left rfl,grow,ite_eq_left rfl]
    have w := (Nat.div_mod_unique (a:=grow n d) (d:=1+2*(n/b))
      (c:=grow (n%b) d-b) (Nat.pos_of_ne_zero z)).mpr
      (by rw [Nat.mul_add,Nat.mul_one];omega)
    exact Prod.ext w.1.symm w.2.symm
  · rw [decide_eq_false t,ite_eq_right (by decide),grow,ite_eq_right (by decide),Nat.zero_add]
    have w := (Nat.div_mod_unique (a:=grow n d) (d:=2*(n/b))
      (c:=grow (n%b) d) (Nat.pos_of_ne_zero z)).mpr ⟨k.symm,by omega⟩
    exact Prod.ext w.1.symm w.2.symm

theorem pair_cap {u v a : Nat} (p : u ≤ a) (q : v ≤ a) :
    width (u,v) ≤ 8*digits a+3 := by
  rw [width_pair]
  have := digits_mono p;have := digits_mono q
  have := (width_nat u).2;have := (width_nat v).2
  omega

variable {I : Type} {N : I → Nat} {s : I → Expr} {a b : I → Nat}
theorem Ready.divmod (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => (a i/b i,a i%b i)) := by
  have m := ((Bounded.const N 8).times h.digits).plus (Bounded.const N 11)
  apply h.onBits (fun i => divStep (b i)) (fun i t => (t/b i,t%b i)) (fun i => shift_div (b i)) _ m
  · intro i t r
    have e := pair_cap (Nat.div_le_self t (b i)) (Nat.mod_le t (b i))
    omega
  · intro J z p v u hv hu hi
    have e := (g.reindex p).after hi
    have value := hv.snd.grow hu
    have large := e.zero.not.and (e.le value)
    exact (hv.fst.grow large).pair (large.ite (value.sub e) value)
  · exact (h.const (0,0)).same (fun i => by simp)

theorem Ready.div (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => a i/b i) := (h.divmod g).fst
theorem Ready.mod (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => a i%b i) := (h.divmod g).snd

end OnlineRTSP.Bit
