import Candidate.RetainLine
namespace OnlineRTSP.Enclose
open Listing Deterministic
variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

def Band.both (d : Band) (f : Int → Bool) := f d.lo && f d.hi

def top (c : Code) (x y : Int) :=
  x*quantum*quantum-(bid c).val.lo*(if c.tag=7 then x else quantum)*y

def score (c : Code) (m n x y : Int) :=
  m*top c x y+n*((quantum-y)*quantum*quantum)

def boxTest (t : Tile) (c : Code) (m n : Int) :=
  t.x.both (fun x => t.y.both (fun y => decide (0 ≤ score c m n x y)))

def budget (c : Code) (x y : Rat) := x-(if c.tag=7 then c.t*x else c.t)*y

def mix (c : Code) (a b x y : Rat) := a*budget c x y+b*(1-y)

theorem bandLift {d : Band} {f : Rat → Rat} (h : d.good x)
    (isLinear : ∃ a b, ∀ z, f z=a+b*z)
    (l : 0 ≤ f (read d.lo)) (r : 0 ≤ f (read d.hi)) : 0 ≤ f x := by
  obtain ⟨a,b,j⟩ := isLinear
  rw [j] at l r ⊢
  by_cases w : 0 ≤ b
  · have := Rat.mul_le_mul_of_nonneg_left h.1 w;grind
  · have := Rat.mul_le_mul_of_nonneg_left h.2 (show 0≤-b by grind);grind

theorem mixX (c : Code) (a b y : Rat) :
    ∃ u v, ∀ x, mix c a b x y=u+v*x := by
  refine ⟨mix c a b 0 y,mix c a b 1 y-mix c a b 0 y,?_⟩
  intro z;unfold mix budget;split <;> grind

theorem mixY (c : Code) (a b x : Rat) :
    ∃ u v, ∀ y, mix c a b x y=u+v*y := by
  refine ⟨mix c a b x 0,mix c a b x 1-mix c a b x 0,?_⟩
  intro z;unfold mix;unfold budget;grind

theorem bid_val (c : Code) : read (bid c).val.lo=c.t := by
  have h := (proposal (Tile.mk (pt 0) (pt 0)) 0 0 c).here
  exact Rat.le_antisymm h.1 h.2

theorem alpha_val (c : Code) : read (alpha c).val.lo=c.a := by
  have h := (installment (Tile.mk (pt 0) (pt 0)) 0 0 c).here
  exact Rat.le_antisymm h.1 h.2

theorem coef_val (j : Nat) : read (facet j).price=(row j).price := by
  rw [←fit];rfl

theorem nonneg_score {m n x y : Int} (w : 0 ≤ score c m n x y) :
    0 ≤ mix c (read m) (read n) (read x) (read y) := by
  have k := Rat.intCast_le_intCast.mpr w
  unfold score top at k
  unfold mix budget
  rw [←bid_val]
  unfold read
  split at k <;> rename_i e
  · rw [ite_eq_left e]
    simp only [Rat.intCast_zero,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,q_cast] at k
    grind
  · rw [ite_eq_right e]
    simp only [Rat.intCast_zero,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,q_cast] at k
    grind

theorem on_box {m n : Int} (k : Within t p X) (w : boxTest t c m n=true) :
    0 ≤ mix c (read m) (read n) p X := by
  have aux (i : Int) (b : t.y.both (fun y => decide (0 ≤ score c m n i y))=true) :
      0 ≤ mix c (read m) (read n) (read i) X := by
    simp only [Band.both,Bool.and_eq_true,decide_eq_true_eq] at b
    exact bandLift (f:=mix c (read m) (read n) (read i)) k.vertical
      (mixY ..) (nonneg_score b.1) (nonneg_score b.2)
  unfold boxTest Band.both at w
  have e := Bool.and_eq_true_iff.mp w
  exact bandLift (f:=fun z => mix c (read m) (read n) z X) k.horizontal
    (mixX ..) (aux _ e.1) (aux _ e.2)

end OnlineRTSP.Enclose
