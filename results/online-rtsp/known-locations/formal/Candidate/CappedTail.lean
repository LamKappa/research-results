import Candidate.BoxLifting
namespace OnlineRTSP.Enclose
open Listing Deterministic
variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}


def advance (c : Code) (p X : Rat) := p+(p-c.q p X)*X/(1-X)
def trial (c : Code) (t : Tile) := t.P.add (((t.P.sub (request c t)).mul t.X).div t.Y)
def below (c : Code) (t : Tile) :=
  decide ((trial c t).val.hi ≤ quantum/2) || boxTest t c (-(quantum+quantum)) quantum
def tailRate (c : Code) (t : Tile) :=
  if c.tag=6 then bid c else if below c t then trial c t else (trial c t).minor half
def tailSum (c : Code) (t : Tile) :=
  if c.tag=6 ∨ below c t=true then remain c t else (remain c t).minor (half.mul t.Y)

def tailCheck (c : Code) (t : Tile) :=
  decide (c.j=7) || (decide (c.j≤4 ∨ c.j=6) && (decide (c.tag=6) || t.Y.positive))

theorem budget_eq (tag : c.tag≠6) (p X : Rat) :
    budget c p X=p-c.q p X*X := by rw [budget,Code.q,ite_eq_right tag]

theorem advance_eq (c : Code) (p : Rat) (pos : 0<1-X) :
    advance c p X*(1-X)=p-c.q p X*X := by
  rw [advance,Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  grind

theorem is_below (k : Within t p X) (tag : c.tag≠6)
    (j : Marks t p X (trial c t) (advance c p X)) (pos : 0<1-X) (hit : below c t=true) :
    advance c p X ≤ 1/2 := by
  rcases Bool.or_eq_true_iff.mp hit with l|r
  · exact j.order (mh ..) (of_decide_eq_true l)
  · have v := on_box k r
    rw [mix,budget_eq tag,read_neg,read_plus,read_unit] at v
    apply Rat.le_of_mul_le_mul_right _ pos;rw [advance_eq c p pos];grind

theorem advance_cut (c : Code) (p : Rat) (pos : 0<1-X) :
    c.tail p X=min (advance c p X) (1/2) := by
  simp only [Code.tail,ite_eq_right (Rat.ne_of_gt pos)]
  apply canonical_tail pos
  rw [min_times _ _ (Rat.le_of_lt pos),advance_eq c p pos,delayed]
  congr 1;grind

theorem advance_mark (k : Within t p X) (z : Portion c t p X)
    (d : t.Y.positive=true) : Marks t p X (trial c t) (advance c p X) :=
  k.markP.add (((k.markP.sub z.Q).mul k.markX).div k.markY d)

theorem cap_at (k : Within t p X) (z : Portion c t p X)
    (tag : c.tag≠6) (d : t.Y.positive=true) (hit : below c t=true) :
    c.tail p X=advance c p X ∧ delayed (p-c.q p X*X) (1-X)=p-c.q p X*X := by
  have a := k.markY.pos d
  have b := is_below k tag (advance_mark k z d) a hit
  have v := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt a)
  rw [advance_eq c p a] at v
  rw [advance_cut c p a,delayed];grind

theorem sixth_at (z : Portion c t p X) (tag : c.tag=6)
    (live : 0<X) (cap : X≤1) :
    0 ≤ c.t ∧ c.t ≤ 1/2 ∧ c.tail p X=c.t ∧
    p-c.q p X*X=c.t*(1-X) ∧ delayed (p-c.q p X*X) (1-X)=p-c.q p X*X := by
  have s := Rat.natCast_le_natCast.mpr (z.rule tag)
  rw [Rat.natCast_ofNat] at s
  have nn : 0 ≤ (c.steps:Rat) := Rat.natCast_nonneg
  have hi : c.t≤1/2 := by unfold Code.t;grind
  have lo : 0≤c.t := by unfold Code.t;grind
  have e : p-c.q p X*X=c.t*(1-X) := by
    rw [Code.q,ite_eq_left tag,Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt live)]
    grind
  have r := Rat.mul_le_mul_of_nonneg_right hi (show 0≤1-X by grind)
  have m : delayed (p-c.q p X*X) (1-X)=p-c.q p X*X := by rw [delayed];grind
  refine ⟨lo,hi,?_,e,m⟩
  dsimp only [Code.tail];split
  · rfl
  · rename_i nonzero
    rw [m,e,Rat.mul_div_cancel nonzero]

end OnlineRTSP.Enclose
