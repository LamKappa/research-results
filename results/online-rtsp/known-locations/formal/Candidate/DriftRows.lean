import Candidate.ProjectionRows
namespace OnlineRTSP.Enclose

structure Line where
  a : Jet
  b : Jet
  c : Jet
  deriving DecidableEq, Repr

def Marks (t : Tile) (p X : Rat) (s : Jet) (x : Rat) :=
  ∃ y, Bounds t p X s x y

def Fails (t : Tile) (p X w h : Rat) (l : Line) :=
  ∃ a b c, Marks t p X l.a a ∧ Marks t p X l.b b ∧ Marks t p X l.c c ∧ a+b*w+c*h≤0

def Band.sided (d : Band) (f : Bool) := if f then -d.hi else d.lo

def Tile.move (t : Tile) (r s : Jet) (f g : Bool) (l : Line) : Row :=
  ⟨(t.range ((l.a.add (l.b.mul r)).add (l.c.mul s))).lo,
    (t.range l.b).sided f,(t.range l.c).sided g⟩

def Signed (f : Bool) (u x : Rat) := 0 ≤ u ∧ x=if f then -u else u

variable {p X w h u v a b c x y : Rat} {t : Tile} {l : Line} {m : List Line}
variable {f g : Bool} {r s : Jet} {d : Band}

theorem chooseSign (x : Rat) : ∃ f u, Signed f u x := by
  by_cases nn : 0 ≤ x
  · exact ⟨false,x,nn,rfl⟩
  · exact ⟨true,-x,by grind,by simp⟩

theorem Signed.lower (m : Signed f u x) (k : d.good b) :
    read (d.sided f)*u ≤ b*x := by
  obtain ⟨nn,e⟩ := m
  cases f
  · simpa only [Band.sided,Bool.false_eq_true,ite_false,e] using
      Rat.mul_le_mul_of_nonneg_right k.1 nn
  · have a := Rat.mul_le_mul_of_nonneg_right k.2 nn
    simp only [Band.sided,ite_true,e,read_neg];grind

theorem scaled_back {A B C : Int} (k : read A + read B*u + read C*v ≤ 0) :
    (Row.mk A B C).allows u v := by
  unfold read at k
  dsimp only [Row.allows];grind

theorem Fails.moved (z : Fails t p X w h l) (k : Within t p X)
    (j : Marks t p X r x) (i : Marks t p X s y)
    (sw : Signed f u (w-x)) (sh : Signed g v (h-y)) :
    (t.move r s f g l).allows u v := by
  obtain ⟨a,b,c,⟨_,A⟩,⟨_,B⟩,⟨_,C⟩,e⟩ := z
  obtain ⟨_,R⟩ := j
  obtain ⟨_,S⟩ := i
  have init := (k.bound ((Estimate.add A (Estimate.mul B R)).add (Estimate.mul C S))).1
  have lin := sw.lower (k.bound B)
  have fin := sh.lower (k.bound C)
  unfold Tile.move;apply scaled_back
  grind

theorem drift_excluded (k : Within t p X) (j : Marks t p X r x) (i : Marks t p X s y)
    (sw : Signed f u (w-x)) (sh : Signed g v (h-y))
    (fail : ∀ l ∈ m, Fails t p X w h l)
    (bad : reject (m.map (t.move r s f g))=true) : False := by
  apply impossible bad sw.1 sh.1
  intro a mem
  obtain ⟨l,q,rfl⟩ := List.mem_map.mp mem
  exact (fail l q).moved k j i sw sh

end OnlineRTSP.Enclose
