import Candidate.InitialPrice
namespace OnlineRTSP.Dilation
open Network Geo
variable {V : Type} [DecidableEq V] {d d' : Network.Space V} {se : List (Geo.Ball V)}
    {s t : Geo.Stage V} {a b c : Geo.Ball V} {pool L : List V}
    {o x y : V} {k u v w K : Rat}


structure Factor {V : Type} (k : Rat) (d d' : Space V) : Prop where
  positive : 0<k
  edge : ∀ x y, d'.d x y=k*d.d x y

omit [DecidableEq V] in
theorem Factor.nonnegative (h : Factor k d d') : 0≤k := Rat.le_of_lt h.positive

theorem cancel_pos (p : 0<k) : k*u≤k*v ↔ u≤v :=
  ⟨fun e => Rat.le_of_mul_le_mul_left e p, fun e => Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt p)⟩

omit [DecidableEq V] in
theorem Factor.bills (h : Factor k d d') (g : Graph V) :
    sumOn g (fare d')=k*sumOn g (fare d) := by
  rw [←sum_left]
  exact sumOn_congr _ (fun _ _ => h.edge ..)

omit [DecidableEq V] in
theorem Factor.length_eq (h : Factor k d d') (x : V) (L : List V) :
    length d' x L=k*length d x L := h.bills _

omit [DecidableEq V] in
theorem Factor.pay_eq (h : Factor k d d') (g : Graph V) (f : Edge V → Rat) :
    pay g f (fare d')=k*pay g f (fare d) := by
  rw [pay,pay,←sum_left]
  apply sumOn_congr
  intro e _
  rw [fare,h.edge,fare];grind

theorem Factor.cut (h : Factor k d d') (all : ∀ x,x∈pool) (nd : L.Nodup) :
    Price.mu pool L d'=k*Price.mu pool L d := by
  obtain ⟨⟨p,v,_,a⟩,b⟩ := Price.price_exact all nd d
  obtain ⟨⟨q,t,_,e⟩,f⟩ := Price.price_exact all nd d'
  have u := f p v
  rw [h.pay_eq,a] at u
  have w := Rat.mul_le_mul_of_nonneg_left (b q t) h.nonnegative
  rw [←h.pay_eq,e] at w
  exact Rat.le_antisymm u w

theorem Factor.tree (h : Factor k d d') (nd : L.Nodup) (home : o∈L) :
    treeCost d' L o≤k*treeCost d L o := by
  obtain ⟨loc,m,_⟩ := spanning_valid nd home (fare d)
  have t := tree_minimal (roots:=[o]) (r:=o) (.head _) (by simpa using home)
    nd loc m (w:=fare d') (fun _ _ => d'.pos ..)
  rw [h.bills (spanning L o (fare d))] at t
  exact t

omit [DecidableEq V] in
theorem Factor.diameter (h : Factor k d d') (L : List V) :
    Geo.diameter d' L=k*Geo.diameter d L := by
  have base (g : Graph V) :
      (g.map (fare d')).foldr max 0=k*(g.map (fare d)).foldr max 0 := by
    induction g with
    | nil => exact (Rat.mul_zero k).symm
    | cons e l ih =>
      rw [List.map_cons,List.map_cons,List.foldr_cons,List.foldr_cons,ih,fare,h.edge,fare]
      by_cases e0 : d.d e.1 e.2≤(l.map (fare d)).foldr max 0
      · have := Rat.mul_le_mul_of_nonneg_left e0 h.nonnegative;grind
      · have := Rat.mul_le_mul_of_nonneg_left
          (show (l.map (fare d)).foldr max 0≤d.d e.1 e.2 by grind) h.nonnegative;grind
  exact base _

theorem Factor.light (h : Factor k d d') (u : Light d L K) : Light d' L K := by
  intro l n m x mem
  have e := h.tree n mem
  have b := Rat.mul_le_mul_of_nonneg_left (u l n m x mem) h.nonnegative
  rw [h.diameter];grind

end OnlineRTSP.Dilation

