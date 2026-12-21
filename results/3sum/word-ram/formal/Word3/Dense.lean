import Word3.Outer

/-! An exact, fully integral dense read. All queries in a batch share
the three transforms and one positive rescaling. Only the proof of the
identity mentions rational numbers. -/
namespace Word3.Dense
open Transform Contraction Banks Frequency Outer Blocks IntegerTable
open scoped Classical

variable {H A C B S D E W X Y Z : Type} {k r d : ℕ}
  [Fintype H] [Fintype A] [Fintype B] [Fintype S] [Fintype D] [Fintype E] [Fintype W] [Fintype X]
  [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq H] [DecidableEq S] [DecidableEq D]
  [DecidableEq E] [DecidableEq W]
  {plus : D → D → D} {merge : S → S → S} {tail : Y → Y → Y}
  {K : Kernel D E plus} {Q : Kernel S W merge} {U : Kernel Y Z tail}

abbrev Left (d k : ℕ) (H A D Y : Type) := Lhs (Pos d k → H) (Pos d k → A) (Pos d k → D) Y
abbrev Right (d k : ℕ) (B X D Y : Type) := Rhs (Pos d k → B) X (Pos d k → D) Y

def scale (d : ℕ) (P : SquareOf H E W A C B k r) (N : Map Q) (V : Map U) :=
  V.scale * (N.axes (Pos d k)).scale * P.scale^d

def signal (P : SquareOf H E W A C B k r) (M : Map K) (N : Map Q) (V : Map U)
    (x : Left d k H A D Y) (y : Right d k B X D Y) (p : X → Pos d k → S)
    (h : Pos d k → H) (o : Pos d k → C) (q : Pos d k → S) (w : Y) : ℤ :=
  rev V (fun z => lower P M N (fun i j a => fwd V (x i j a) z)
    (fun i j a => fwd V (y i j a) z) p h o q) w

def get (P : SquareOf H E W A C B k r) (M : Map K) (N : Map Q) (V : Map U)
    (x : Left d k H A D Y) (y : Right d k B X D Y) (p : X → Pos d k → S)
    (h : Pos d k → H) (o : Pos d k → C) (q : Pos d k → S) (w : Y) : ℤ :=
  signal P M N V x y p h o q w / scale d P N V

theorem signal_eq {P : SquareOf H E W A C B k r} (M : Map K) (N : Map Q) (V : Map U)
    {T : Aux H C A B S D} (hP : P.Valid (Table.lift (entry K Q T)))
    (x : Left d k H A D Y) (y : Right d k B X D Y) (p : X → Pos d k → S)
    (h : Pos d k → H) (o : Pos d k → C) (q : Pos d k → S) (w : Y) :
    (signal P M N V x y p h o q w : ℚ) = scale d P N V *
    full (fun a b i => plus (a i) (b i)) (fun a b i => merge (a i) (b i)) tail (aux T)
      x y p h o q w := by
  rw [signal, rev_val]
  simp only [low_value M N hP, mul_assoc, ← Finset.mul_sum]
  rw [tail_law V]
  unfold scale
  push_cast
  ring

theorem get_eq {P : SquareOf H E W A C B k r} (M : Map K) (N : Map Q) (V : Map U)
    {T : Aux H C A B S D} (hP : P.Valid (Table.lift (entry K Q T)))
    (x : Left d k H A D Y) (y : Right d k B X D Y) (p : X → Pos d k → S)
    (h : Pos d k → H) (o : Pos d k → C) (q : Pos d k → S) (w : Y)
    {answer : ℤ} (ha : full (fun a b i => plus (a i) (b i)) (fun a b i => merge (a i) (b i))
       tail (aux T) x y p h o q w = (answer:ℚ)) :
    get P M N V x y p h o q w = answer := by
  have hsig := signal_eq M N V hP x y p h o q w
  rw [ha] at hsig
  have he : signal P M N V x y p h o q w = (scale d P N V : ℤ)*answer := by exact_mod_cast hsig
  have hpos : 0 < scale d P N V :=
    Nat.mul_pos (Nat.mul_pos V.pos (N.axes _).pos) (Nat.pow_pos P.pos)
  rw [get, he, Int.mul_ediv_cancel_left _ (by exact_mod_cast hpos.ne')]

end Word3.Dense
