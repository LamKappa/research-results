import Candidate.CappedTail
namespace OnlineRTSP.Enclose
open Listing Deterministic

def wage (c : Code) (t : Tile) :=
  if c.j=7 then one else (coeff c.j).mul (tailRate c t)

def onward (c : Code) (t : Tile) :=
  let B := remain c t
  if c.j=7 then (((half.mul t.Y).sub B).minor zero).sub B else
    (t.Y.neg.mul (expense c.j (tailRate c t) zero)).sub
      ((one.add (wage c t)).mul (B.sub (tailSum c t)))

structure Post (c : Code) (t : Tile) (p X : Rat) : Prop where
  mode : Permitted c.j (c.tail p X) (p-c.q p X*X) (1-X)
  sum : c.j≠7 → Marks t p X (tailSum c t) (delayed (p-c.q p X*X) (1-X))
  fraction : c.j≠7 → Marks t p X (tailRate c t) (c.tail p X)
  positive : c.j≠7 → c.tag≠6 → t.Y.positive=true

variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem post_sale (k : Within t p X) (z : Portion c t p X) (s : Situation p h X w)
    (ok : tailCheck c t=true) : Post c t p X := by
  simp only [tailCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  by_cases j : c.j=7
  · exact ⟨.inl j,fun a => False.elim (a j),fun a => False.elim (a j),fun a => False.elim (a j)⟩
  have ⟨policy,tag⟩ := ok.resolve_left j
  have pos := fun (_ : c.j≠7) (a : c.tag≠6) => tag.resolve_left a
  by_cases e : c.tag=6
  · obtain ⟨l,r,u,v,b⟩ := sixth_at z e s.live s.cap
    refine ⟨.inr ⟨policy,?_,?_,?_⟩,fun _ => ?_,fun _ => ?_,pos⟩
    · rwa [u]
    · rwa [u]
    · rw [u,b,v]
    · rw [tailSum,ite_eq_left (Or.inl e),b];exact z.idle
    · rw [tailRate,ite_eq_left e,u];exact proposal ..
  have y := pos j e
  have hi := k.markY.pos y
  have probeRate := advance_mark k z y
  have nonneg : 0 ≤ advance c p X := by
    apply Rat.le_of_mul_le_mul_right _ hi
    rw [Rat.zero_mul,advance_eq c p hi];have := z.ok.2.2;grind
  have m : Permitted c.j (c.tail p X) (p-c.q p X*X) (1-X) := by
    rw [advance_cut c p hi]
    refine .inr ⟨policy,?_,?_,?_⟩
    · rw [Rat.min_def];split
      · exact nonneg
      · decide +kernel
    · rw [Rat.min_def];split <;> grind
    rw [min_times _ _ (Rat.le_of_lt hi),advance_eq c p hi,delayed]
    congr 1;grind
  refine ⟨m,fun _ => ?_,fun _ => ?_,pos⟩
  · by_cases h : below c t=true
    · rw [tailSum,ite_eq_left (Or.inr h),(cap_at k z e y h).2];exact z.idle
    · rw [tailSum,ite_eq_right (show ¬(c.tag=6 ∨ below c t=true) by grind),delayed]
      exact z.idle.minor (((mh ..).mul k.markY).move (by grind))
  · rw [tailRate,ite_eq_right e];split
    · rename_i h;rw [(cap_at k z e y h).1];exact probeRate
    · rw [advance_cut c p hi];exact probeRate.minor (mh ..)

theorem Post.wages (a : Post c t p X) : Marks t p X (wage c t) (c.M p X) := by
  unfold wage Code.M slopeOf
  split
  · exact m1 ..
  · rename_i j;exact (mr ..).mul (a.fraction j)

theorem carry_expansion (j : Nat) (x B y : Rat) :
    carryPrice j x B y-B=if j=7 then min (1/2*y-B) 0-B else
     -y*loss j x 0-(1+slopeOf j x)*(B-delayed B y) := by
  unfold carryPrice;split
  · unfold delayed;grind
  · grind

theorem Post.brought (a : Post c t p X) (k : Within t p X) (z : Portion c t p X) :
    Marks t p X (onward c t)
      (carryPrice c.j (c.tail p X) (p-c.q p X*X) (1-X)-(p-c.q p X*X)) := by
  rw [carry_expansion,onward];split
  · exact ((((mh ..).mul k.markY).sub z.idle).minor (mz ..)).sub z.idle
  · rename_i j
    exact (k.markY.neg.mul ((a.fraction j).expense (mz ..) c.j)).sub
      (((m1 ..).add a.wages).mul (z.idle.sub (a.sum j)))

end OnlineRTSP.Enclose
