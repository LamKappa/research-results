import Candidate.ExitPricing
namespace OnlineRTSP.Enclose
open Listing Deterministic Refill

variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem loss_cancel {P : Rat} (r : i≠5) (e : P*(1-X)=p-q*X) :
    loss i p X-(1-X)*loss i P 0=X*(loss i p X-(p-q)*grad i p P) := by
  have k := grad_exact r p P X
  have d : (1-X)*(p-P)= -(p-q)*X := by grind
  have l := congrArg (fun t => grad i p P*t) d
  have j := congrArg (fun t => (1-X)*t) k
  grind

theorem share_cancel {P : Rat} (u : 0 < 1-X) (d : 0 < X) (e : P*(1-X)=p-q*X)
    (m a : Rat) : m*P-a-m*p=X*(m*(p-q)/(1-X)-a/X) := by
  have n := Rat.div_mul_cancel (a:=m*(p-q)) (Rat.ne_of_gt u)
  have z := Rat.div_mul_cancel (a:=a) (Rat.ne_of_gt d)
  rw [show X*(m*(p-q)/(1-X)-a/X)=X*(m*(p-q)/(1-X))-a by grind]
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ u <;>
    have v := congrArg (fun k => X*k) n <;>
    have b := congrArg (fun k => m*k) e <;> grind

theorem price_cancel {P : Rat} (j : i≠7) (r : i≠5)
    (u : 0 < 1-X) (d : 0<X) (e : P*(1-X)=p-q*X)
    (lim : delayed (p-q*X) (1-X)=p-q*X)
    (line : chargeLine q a b w=x+y*w)
    (lose : saleQuote i p h X w q P a b true ≤ guarantee i p h X) :
    let M := shareBefore (slopeOf i P) a true
    loss i p X-(p-q)*grad i p P-x-M*q+(M-y)*w+
      ((row i).price*(p-q)/(1-X)-a/X)*h≤0 := by
  have k := loss_cancel r e
  have t := share_cancel u d e (row i).price a
  have z := congrArg (fun v => v*h) t
  simp only [saleQuote,carryPrice,ite_eq_right j,lim,slopeOf,shareBefore,ite_true,
    line,guarantee] at lose ⊢
  apply Rat.le_of_mul_le_mul_left _ d;rw [Rat.mul_zero];grind

theorem mark_marginal (k : Within t p X) (z : Portion c t p X)
    (a : t.Y.positive=true) (v : c.chain=0 ∨ t.X.positive=true) :
    Marks t p X (marginal c t) ((row c.j).price*(p-c.q p X)/(1-X)-c.a/X) := by
  have j := ((mr t p X c.j).mul (k.markP.sub z.Q)).div k.markY a
  rw [marginal];split
  · rename_i r;rw [chain_zero.mpr r]
    apply j.move;rw [Rat.div_def 0,Rat.zero_mul];grind
  · rename_i r;exact j.sub ((installment ..).div k.markX (v.resolve_left r))

theorem rescaled (k : Within t p X) (s : Situation p h X w) (tag : 4<c.tag)
    (z : Portion c t p X) (d : Post c t p X) (a : Charge c t p X)
    (live : c.chain=0 ∨ t.X.positive=true) (f : fast i t c=true)
    (lose : c.value p h X w ≤ guarantee i p h X) :
    Fails t p X w h (scaledSale i t c) := by
  simp only [fast,Bool.and_eq_true,decide_eq_true_eq] at f
  obtain ⟨⟨b,j,rfl,o⟩,cap⟩ := f
  have v := d.positive j b
  have l := (cap_at k z b v cap).2
  have ⟨g,_,_,r⟩ := d.mode.resolve_left j
  rw [l] at r
  have M := d.shared_fee
  obtain ⟨x,y,E,F,H⟩ := a.split
  refine ⟨_,_,_,(((k.cost c.j).sub ((k.markP.sub z.Q).mul
    (k.markP.divided (d.fraction j) c.j))).sub E).sub
    (M.mul z.Q),M.sub F,mark_marginal k z v live,?_⟩
  rw [sale_case tag,o] at lose
  rw [deduct,Code.M,o]
  exact price_cancel j (by omega) (k.markY.pos v) s.live r l (H w) lose

theorem sale (k : Within t p X) (s : Situation p h X w) (tag : 4<c.tag)
    (z : Portion c t p X) (ok : saleTest i t c=true) :
    Certified i t p h X w c (saleLine i t c) := by
  simp only [saleTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨tail,lower⟩,fees⟩,v⟩ := ok
  have j := post_sale k z s tail
  have a := charged z fees
  refine ⟨ok_sale k tag z j a lower,fun lose => ?_⟩
  rw [saleLine];split
  · rename_i f
    have l : c.chain=0 ∨ t.X.positive=true := by simpa [f] using v
    exact rescaled k s tag z j a l f lose
  · exact normal k tag z j a lose

end OnlineRTSP.Enclose
