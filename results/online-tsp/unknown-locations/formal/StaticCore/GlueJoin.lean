import StaticCore.JoinSide

namespace OnlineRTSP.Join
open Network
variable {V E : Type} {p : Instance V E} {l : List E} {s : Mask V} {u v : Mask E} {e : E}

def across (p : Instance V E) (s : Mask V) (u v : Mask E) : Mask E :=
  fun i => if touches p s i then u i else v i

theorem subset_side {u v : Mask E} (k : ValidSide p l s u)
    (same : ∀ i ∈ l, touches p s i=true → v i=u i) : ValidSide p l s v := by
  intro c h
  rw [←k c h]
  apply toggle_agree
  intro i m
  by_cases b : touches p s i=true
  · rw [same i m b]
  · have z := side_eq p s c h (Bool.eq_false_iff.mpr b)
    rw [z];simp

theorem combine_sides (a : ValidSide p l s u) (b : ValidSide p l (neg s) u) :
    Solves p l u := by
  intro c
  let lft := fun i => s i && c i
  let rgt := fun i => !(s i) && c i
  have eq : (fun i => lft i ^^ rgt i) = c := by
    funext i;unfold lft rgt;cases s i <;> cases c i <;> rfl
  have first := a lft (by intro i h;simp [lft,h])
  have second := b rgt (by intro i h;unfold neg at h;unfold rgt;grind)
  rw [←eq,left_plus,rhs_plus,first,second]

theorem assembled (a : ValidSide p l s u) (b : ValidSide p l (neg s) v)
    (x : OnlyBridge p l s u e) (y : OnlyBridge p l (neg s) v e) :
    Solves p l (across p s u v) := by
  apply combine_sides (s:=s)
  · apply subset_side a
    intro i _ h;simp [across,h]
  · apply subset_side b
    intro i m t
    unfold across
    split
    · rename_i k
      have c : cross p s i=true := by
        unfold touches neg at t
        unfold touches at k
        unfold cross;grind
      have v := y i m (by rw [flip_cut];exact c)
      exact Bool.eq_iff_iff.mpr ((x i m c).trans v.symm)
    · rfl

theorem only_one [DecidableEq E] (d : l.Nodup) (m : e ∈ l) (hit : cross p s e=true)
    (x : OnlyBridge p l s u e) (w : E → Rat) :
    bill l (fun i => cross p s i && u i) w=w e := by
  have one := (x _ m hit).mpr rfl
  have off (i) (a : i ∈ l.erase e) :
      chooseOn (fun t => cross p s t && u t) w i=0 := by
    have ne := gone d m i a
    have t := x i (in_previous a)
    simp only [chooseOn];grind
  rw [pop_cost m]
  have empty := sumOn_congr (l.erase e) (g:=fun _ => 0) off
  rw [all_zero] at empty
  change chooseOn _ _ e + sumOn _ _ = _
  rw [empty,Rat.add_zero]
  simp [chooseOn,one,hit]

theorem charges_combined [DecidableEq E] (d : l.Nodup) (m : e ∈ l)
    (hit : cross p s e=true) (x : OnlyBridge p l s u e) (w : E → Rat) (v : Mask E) :
    bill l (across p s u v) w=sidePayment p l s u w + sidePayment p l (neg s) v w + w e := by
  have z := only_one d m hit x w
  calc
    _ = sidePayment p l s u w + sidePayment p l (neg s) v w +
        bill l (fun i => cross p s i && u i) w := by
      unfold sidePayment bill
      rw [←sumOn_add,←sumOn_add]
      apply sumOn_congr
      intro i _
      simp only [chooseOn,across,internal,touches,cross,neg]
      grind
    _ = _ := by rw [z]

theorem price_partition (p : Instance V E) (l : List E) (s : Mask V) (x w : E → Rat) :
    weight l x w = contributed p l s x w + contributed p l (neg s) x w+
      bill l (cross p s) (fun i => x i*w i) := by
  unfold weight contributed bill
  rw [←sumOn_add,←sumOn_add]
  apply sumOn_congr
  intro i _
  simp only [chooseOn,internal,neg,cross];grind

end OnlineRTSP.Join
