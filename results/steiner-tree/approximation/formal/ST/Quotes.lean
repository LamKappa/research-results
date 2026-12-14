import ST.Window
import ST.Discount
/-! The last two linear tests of an action jointly pay the maximum
in the fifth term of the local rule. -/
namespace ST.Local
open Deal
variable {E : Type} {p : Input E}

noncomputable def Input.read (p : Input E) (i u v : ℕ) : Book
  | .p => p.eval (fun h s => if h=1 ∧ s=side i then 1 else 0)
  | .q => p.eval (fun h s => if h=1 ∧ s≠side i then 1 else 0)
  | .l => p.eval (fun h s => deep (fstArm i) h s (h+1))
  | .l' => p.eval (fun h s => deep (fstArm i) h s h)
  | .r => p.eval (fun h s => deep (sndArm i) h s h)
  | .r' => p.eval (fun h s => deep (sndArm i) h s (h-1))
  | .z => p.eval (fun h s => deep (sndArm i) h s (max 3 h))
  | .x => p.eval (fun h s => deep (other (fstArm i)) h s (h-1))
  | .x' => p.eval (fun h s => deep (other (fstArm i)) h s (min (u+1) (h-1)))
  | .u => p.eval (fun h s => deep (other (sndArm i)) h s (h-1))
  | .u' => p.eval (fun h s => deep (other (sndArm i)) h s (min (v+1) (h-1)))
  | .tax => p.eval (fee i (3+u+v))

theorem Input.eval_eq (p : Input E) {f g : ℕ → ℕ → ℚ}
    (e : ∀ h s, 1 ≤ h → s < slotCount h → f h s = g h s) :
    p.eval f = p.eval g :=
  Finset.sum_congr rfl fun x hx => by rw [e _ _ (p.positive _ hx) (p.valid _ hx)]

theorem Input.ga (p : Input E) (i u v) :
    p.eval (Local.ga i) = g (p.read i u v) := by
  rw [g,read,read,←Input.eval_sub]
  apply p.eval_eq
  intro h s _ _
  rw [Local.ga,deep,deep,gap_next]
  split <;> simp

theorem Input.gr (p : Input E) (i u v) :
    p.eval (Local.gr i) = Deal.gr (p.read i u v) := by
  rw [Deal.gr,read,read,←Input.eval_sub]
  apply p.eval_eq
  intro h s _ _
  rw [Local.gr,deep,deep,gap]
  split <;> simp

theorem Input.head (p : Input E) (i u v) :
    p.eval (root i) = alpha (p.read i u v) := by
  rw [alpha,read,read,show (2:ℝ)=((2:ℚ):ℝ) by norm_num,←Input.eval_div,←Input.eval_add]
  apply p.eval_eq
  intro h s _ _
  unfold root
  by_cases t : h=1 <;> by_cases e : s=side i <;> norm_num [t,e]

theorem Input.slope (p : Input E) (i u v) (hi : i<8) :
    p.eval (slide i) = slip (p.read i u v) := by
  rw [slip,read,read,read,read,show (2:ℝ)=((2:ℚ):ℝ) by norm_num,
    ←Input.eval_sub,←Input.eval_div,←Input.eval_add,←Input.eval_sub]
  apply p.eval_eq
  intro h s h1 _
  have zz : 2 ≤ h ↔ h ≠ 1 := by omega
  by_cases t : h=1
  · simp only [slide,deep,t,ite_true,show ¬2≤1 by decide,false_and,true_and,ite_false]
    by_cases z : s=side i <;> norm_num [z]
  have xx : (s=fstArm i → s≠sndArm i) ∨ i≥8 := by
    by_cases he : i<8
    · left;unfold fstArm sndArm side;omega
    right;omega
  simp only [slide,deep,zz,t,ne_eq,not_false_eq_true,false_and,true_and,ite_false,
    zero_sub]
  split
  · rename_i e
    simp [xx.resolve_right (by omega) e]
  · split <;>simp

theorem Input.eval_numer (p : Input E) (i u v m) (hi : i<8) :
    p.eval (numer i u v m) =
      let b := p.read i u v
      match m with
      | 0 => g b
      | 1 => slip b
      | 2 => M b
      | 3 => N b + Deal.gr b
      | 4 => N b
      | _ => alt b := by
  have a : p.eval (mTerm i u) = M (p.read i u v) := by
    unfold mTerm
    rw [p.eval_sub,p.eval_add,p.head i u v,M,read,read]
  have b : p.eval (nTerm i v) = N (p.read i u v) := by
    unfold nTerm
    rw [p.eval_sub,p.eval_add,p.head i u v,N,read,read]
  have c : p.eval (altTerm i v) = alt (p.read i u v) := by
    unfold altTerm
    rw [p.eval_sub,p.eval_add,p.ga i u v,alt,read,read]
  dsimp only
  split
  · exact p.ga i u v
  · exact p.slope i u v hi
  · exact a
  · change p.eval (fun t s => nTerm i v t s + Local.gr i t s) = _
    rw [p.eval_add,b,p.gr i u v]
  · exact b
  rw [show numer i u v m = altTerm i v by
    funext h s
    unfold numer
    split <;> first | rfl | contradiction]
  exact c

end ST.Local
