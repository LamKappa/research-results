import RP.SF167.TimeLeaves
namespace Tempo.Wood
open R67 R67.Net R67.ForestDP Finset Function
variable {V E D : Type} [DecidableEq V] [DecidableEq E] {g : Net V E D}
    {ns : List (Leaf V E)} {w : Leaf V E} {vs : List V} {es : List E}
    {a : ForestDP.Input V E ℚ} {f : Unary V ℚ} {n : ℕ} {d : Chart} {m : Scale}

open R67.Parcel.Dispatch (breaks Cut)

def forward (a : ForestDP.Input V E ℚ) (w : Leaf V E) (f : Unary V ℚ) :
    Unary V ℚ := fun v b => f v b + if v=w.y then (row a f w b).2 else 0

def terminal (a : ForestDP.Input V E ℚ) (f : Unary V ℚ) (x : V) :=
  argmin (f x) (a.allowed x) x

def prior (a : ForestDP.Input V E ℚ) (f : Unary V ℚ) (l : List (Leaf V E)) :=
  l.foldl (fun f w => forward a w f) f

def rows (a : ForestDP.Input V E ℚ) (f : Unary V ℚ) (l : List (Leaf V E)) :=
  (breaks l).map fun c => (c.2.1,prior a f c.1)

def recover (a : ForestDP.Input V E ℚ) (r : Leaf V E × Unary V ℚ) (z : V → V) :=
  fun v => if v=r.1.x then (row a r.2 r.1 (z r.1.y)).1 else z v

omit [DecidableEq E] in
theorem row_cons (a : ForestDP.Input V E ℚ) (f : Unary V ℚ) (w : Leaf V E)
    (l : List (Leaf V E)) :
    rows a f (w::l)=(w,f)::rows a (forward a w f) l := by
  rw [rows,breaks,List.map_cons,List.map_map];rfl

omit [DecidableEq E] in
theorem peel_eq (ha : Valid a) (l : List (Leaf V E)) (f : Unary V ℚ) :
    (rows a f l).foldr (recover a) (terminal a (prior a f l)) = keyedSolve a l f := by
  rw [keyed_eq a ha]
  induction l generalizing f with
  | nil => rfl
  | cons w l ih =>
    have hu : ForestDP.update f w (tab a f w)=forward a w f := by
      funext x b;rw [ForestDP.update,tab_correct _ _ _ _ (ha.full b)];rfl
    rw [row_cons,List.foldr_cons,ForestDP.solve,hu]
    have hz : prior a f (w::l) = prior a (forward a w f) l := rfl
    rw [hz,ih]
    funext v
    dsimp only [readRow,recover]
    rw [tab_correct _ _ _ _ (ha.full _)]

omit [DecidableEq E] in
theorem step (h : ∀ i x y,d.accepts m (a.pairCost i x y))
    (hf : ∀ x y,(d.grow n).accepts m (f x y)) (w : Leaf V E) (x y : V) :
    (d.grow (n+2)).accepts m (forward a w f x y) := by
  rw [forward]
  refine chart_sum (Chart.nextChart (hf x y)) ?_
  split
  · dsimp only [row,ForestDP.fee]
    refine chart_sum (hf _ _) ?_
    split <;> exact (h _ _ _).raise _
  exact Chart.zero _ _

omit [DecidableEq E] in
theorem table_range (h : ∀ i x y,d.accepts m (a.pairCost i x y))
    (hf : ∀ x y,d.accepts m (f x y)) (l : List (Leaf V E)) (x y : V) :
    (d.grow (2*l.length)).accepts m (l.foldr (forward a) f x y) := by
  induction l generalizing x y with
  | nil => exact (hf _ _).raise _
  | cons w l ih =>
    rw [List.length_cons,Nat.mul_succ,List.foldr_cons]
    exact step h ih w x y
end Tempo.Wood
