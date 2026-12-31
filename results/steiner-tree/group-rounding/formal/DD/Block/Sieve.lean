import DD.Block.Event

/-! A non-overlapping block needs only one exchange. A close pair
may instead be paid through the three-label opening layer. -/
namespace DD.Block
open KSum Price Clock Twig Budget Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}

structure Clear (A : World V ι) (a b c : V) : Prop where
  ab : both A a b ≤ 1/100
  ac : both A a c ≤ 1/100
  bc : both A b c ≤ 1/100

variable {x y z u v w r : V}

theorem small5 (a : x ∈ A.U) (b : y ∈ A.U) (s : z ∈ A.U) (c : u ∈ A.U)
    (d : v ∈ A.U) (p : Clear A x y z) (q : Clear A z u v)
    (l : both A y v ≤ 1/4) (f : both A x v ≤ 1/2) :
    Room A {z,v} x y u := by
  apply room2 a b c s d
  · linarith only [p.ac,f]
  · linarith only [p.bc,l]
  · rw [commute A u z];linarith only [q.ab,q.bc]

theorem ample {a z v : V} (d : v ∈ A.U) (h : 1/4 ≤ both A z v)
    (k : both A a z ≤ 1/100) :
    both A a z + both A a v ≤ 4/5 := by
  have m := triangle d a z
  rw [commute A v a,commute A v z] at m
  linarith only [m,h,k]

theorem large6 (a : x ∈ A.U) (b : y ∈ A.U) (s : z ∈ A.U) (c : u ∈ A.U)
    (d : v ∈ A.U) (p : Clear A x y z) (q : Clear A z w u)
    (l : 1/4 ≤ both A z v) : Room A {z,v} x y u :=
  room2 a b c s d (ample d l p.ac) (ample d l p.bc)
    (ample d l (by rw [commute A u z];exact q.ac))

/-- Positions from -6 through 0 are x,y,z,w,r,u,v. -/
theorem large7 (a : x ∈ A.U) (b : y ∈ A.U) (s : z ∈ A.U) (c : u ∈ A.U)
    (d : v ∈ A.U) (e : w ∈ A.U)
    (p : Clear A x y z) (q : Clear A y z w) (k : Clear A w r u)
    (l : Clear A r u v)
    (small : both A x w ≤ 1/4) (large : 1/2 ≤ both A z v) :
    Room A {z,w,v} x y u := by
  apply room3 a b c s e d
  · have f := triangle d x z
    rw [commute A v x,commute A v z] at f
    linarith only [f,small,large,p.ac]
  · have f := triangle d y z
    rw [commute A v y,commute A v z] at f
    linarith only [f,large,p.bc,q.ac]
  · have f := triangle s u v
    rw [commute A z u] at f
    rw [commute A u w]
    linarith only [f,large,k.ac,l.bc]

/-- Ten positions along one downward path. The first (a guard)
is not used among the nine labels in this statement. -/
theorem choose {a b c d e f g h i : V} (ua : a ∈ A.U) (ub : b ∈ A.U) (uc : c ∈ A.U)
    (ud : d ∈ A.U) (ue : e ∈ A.U) (uf : f ∈ A.U) (ug : g ∈ A.U)
    (uh : h ∈ A.U) (ui : i ∈ A.U)
    (q1 : Clear A a b c) (_q2 : Clear A b c d) (q3 : Clear A c d e)
    (q4 : Clear A d e f) (q5 : Clear A e f g) (q6 : Clear A f g h) (q7 : Clear A g h i) :
    Room A {g,i} e f h ∨ Room A {f,i} d e h ∨
    Room A {e,f,i} c d h ∨ Room A {c,f} a b e := by
  by_cases u : 1/4 ≤ both A f i
  · exact .inr (.inl (large6 ud ue uf uh ui q4 q6 u))
  by_cases v : 1/4 ≤ both A c f
  · exact .inr (.inr (.inr (large6 ua ub uc ue uf q1 q3 v)))
  rcases le_total (both A e i) (1/2) with l|l
  · exact .inl (small5 ue uf ug uh ui q5 q7 (le_of_not_ge u) l)
  · exact .inr (.inr (.inl (large7 uc ud ue uh ui uf q3 q4 q6 q7 (le_of_not_ge v) l)))
end
end DD.Block
