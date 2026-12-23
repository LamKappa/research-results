import Candidate.PrimeStart
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}
variable {job : Listing.Station Y0} {g0 : Enclose.Book} {l : List (Listing.Station Y0)}
    {parts : Y0 → List Y0} {x0 home : Y0} {tr : Listing.Trip Y0}

theorem first_same (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (initial : Admissible pool parts (job::l)) (fund : allowed (job::l) b)
    (positive : 0<job.2.2.1) (same : Drive.See π σ now) (time : Rat) :
    Matches now (advanced g0 d0 pool π job time (sizeOfList (job::l)) b)
      (advanced g0 d0 pool σ job time (sizeOfList (job::l)) b) := by
  have st := initial.here (compatible initial fund)
  have pos : 0<sizeOfList (job::l) := by have := st.left;grind
  exact head_same f strict st positive (fund.relative pos) same time

theorem visible_boost (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (initial : Admissible pool parts l) (fund : allowed l b) (o x : Y0) (time : Rat)
    (same : Drive.See π σ now) :
    SameTrip now (boosted g0 d0 pool π o b l x time) (boosted g0 d0 pool σ o b l x time) := by
  induction l generalizing x time with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons a l ih =>
    let t := time+d0.d x a.1
    rw [boosted,boosted];dsimp only
    split
    · rename_i c
      let u := advanced g0 d0 pool π a t (sizeOfList (a::l)) b
      let v := advanced g0 d0 pool σ a t (sizeOfList (a::l)) b
      have start := first_advance f strict initial fund c π t
      have end0 := first_advance f strict initial fund c σ t
      have first := (execution f strict initial.tail start.remaining π o a.1 u.1.1 u.2.1).visits.1
      have second := (execution f strict initial.tail end0.remaining σ o a.1 v.1.1 v.2.1).visits.1
      refine next_leg (first_same f strict initial fund c same t)
        (first_same f strict initial fund c same.reverse t) first second ?_ time
      intro e;unfold u v;rw [←e]
      exact trip_known f strict initial.tail start.remaining o a.1 _ _ same
    · rename_i c
      have z : a.2.2.1=0 := by have := (initial _ (.head _)).2;grind
      have rem := fund.skip z
      have st := initial.here (compatible initial fund)
      let u := handle g0 d0 pool π a false t (sizeOfList (a::l)) b 0
      let v := handle g0 d0 pool σ a false t (sizeOfList (a::l)) b 0
      have first := (starts f strict initial.tail rem π o a.1 u.1.1).visits.1
      have second := (starts f strict initial.tail rem σ o a.1 v.1.1).visits.1
      refine next_leg (st.same f strict t false same)
        (st.same f strict t false same.reverse) first second ?_ time
      intro e;unfold u v;rw [←e]
      exact ih initial.tail rem a.1 _

end OnlineRTSP.HeadRule

