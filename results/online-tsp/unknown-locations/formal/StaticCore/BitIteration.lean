import StaticCore.BitNat
namespace OnlineRTSP.Bit
open Stack

variable {A B I : Type}

def repeatN (f : B → B) (v : B) : Nat → B
  | 0 => v
  | n+1 => f (repeatN f v n)

theorem repeat_succ (f : B → B) (v : B) (n : Nat) : repeatN f v (n+1)=repeatN f (f v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatN,ih,repeatN]

theorem repeat_list (f : B → B) (v : B) (l : List A) :
    l.foldl (fun u _ => f u) v=repeatN f v l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons,ih,List.length_cons,repeat_succ]

theorem little_fold (l : Bits) : l.reverse.foldl grow 0 = unLittle l := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,unLittle,grow]

variable [Codec A] [Codec B]
variable {n : I → Nat} {s : I → Expr} {l : I → List A} {init : I → B}

theorem Ready.repeatN (data : Ready n s l) (base : Ready n s init)
    (f : I → B → B) {m : I → Nat} (size : Bounded n m)
    (limit : ∀ i k, k ≤ (l i).length → width (Bit.repeatN (f i) (init i) k) ≤ m i)
    (step : ∀ {J : Type} {z : J → Expr} (p : J → I) (v : J → B),
       Ready (fun j => n (p j)) z v →
       Ready (fun j => n (p j)) z (fun j => s (p j)) →
       Ready (fun j => n (p j)) z (fun j => f (p j) (v j))) :
    Ready n s (fun i => Bit.repeatN (f i) (init i) (l i).length) := by
  let F := fun i (u : B) (_ : A) => f i u
  have short : SmallSteps n l init F := by
    apply (size.reindex AtStep.i).le
    intro j
    simp only [AtStep.acc,F,repeat_list]
    apply limit
    rw [j.eq,List.length_append];omega
  have out := data.foldWith base short (fun _ acc hi => step AtStep.i _ acc hi)
  exact out.same (fun i => repeat_list (f i) (init i) (l i))

theorem Ready.lengthBound (h : Ready n s l) : Bounded n (fun i => (l i).length) :=
  h.bound.le (fun i => Nat.le_of_succ_le (width_length (l i)))

theorem Ready.unLittle {u : I → Bits} (data : Ready n s u) :
    Ready n s (fun i => OnlineRTSP.unLittle (u i)) := by
  let init := fun _ : I => 0
  have short : SmallSteps n (fun i => (u i).reverse) init (fun _ => Bit.grow) := by
    apply (((Bounded.const _ 4).times (data.rev.reindex AtStep.i).bound).plus
      (Bounded.const _ 1)).le
    intro j
    have p : j.acc init (fun _ => Bit.grow) = OnlineRTSP.unLittle j.prev.reverse := by
      simpa only [AtStep.acc,init,List.reverse_reverse] using little_fold j.prev.reverse
    have m := unLittle_fits j.prev.reverse
    have b := digits_bound (Nat.lt_of_lt_of_le m (Nat.pow_le_pow_right
      (by decide) (Nat.le_succ _))) (by omega)
    rw [List.length_reverse] at b
    have d := width_length j.prev
    have := j.prev_le
    rw [p];exact Nat.le_trans (width_nat _).2 (by omega)
  have r := data.rev.foldWith (data.const 0) short (fun a u _ => u.grow a)
  exact r.same (fun i => little_fold (u i))

theorem Ready.not {v : I → Bool} (h : Ready n s v) : Ready n s (fun i => !(v i)) :=
  (h.ite (h.const false) (h.const true)).same (fun i => by cases v i <;> rfl)

theorem Ready.and {u v : I → Bool} (h : Ready n s u) (g : Ready n s v) :
    Ready n s (fun i => u i && v i) :=
  (h.ite g (h.const false)).same (fun i => by cases u i <;> rfl)

theorem Ready.or {u v : I → Bool} (h : Ready n s u) (g : Ready n s v) :
    Ready n s (fun i => u i || v i) :=
  (h.ite (h.const true) g).same (fun i => by cases u i <;> rfl)

theorem Ready.xor {u v : I → Bool} (h : Ready n s u) (g : Ready n s v) :
    Ready n s (fun i => u i ^^ v i) :=
  (h.ite g.not g).same (fun i => by cases u i <;> cases v i <;> rfl)

end OnlineRTSP.Bit
