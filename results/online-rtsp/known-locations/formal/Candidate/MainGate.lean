import Candidate.SpendRecords
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}
variable {job : Listing.Station Y0} {g0 : Enclose.Book} {l : List (Listing.Station Y0)}
    {parts : Y0 → List Y0} {x0 home : Y0} {tr : Listing.Trip Y0}

def mainFit (g : Enclose.Book) (d : Space Y0) (pool : List Y0)
    (parts : Y0 → List Y0) (π : Y0 → Rat) (legs : List (Leg Y0)) :=
  ∀ y jobs, legs=y::jobs →
    let tail := jobs.map Prod.snd
    let e := headOn g d pool π y
    Admissible pool parts tail ∧ Listing.Feasible tail e.2.2.1 e.2.2.2.1

theorem mainFit_ok (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (initial : Admissible pool parts l) (fund : allowed l b)
    (π : Y0 → Rat) (x : Y0) (time : Rat) :
    mainFit g0 d0 pool parts π ((predicted g0 d0 pool π x time b l).2.dropWhile light) := by
  induction l generalizing x time with
  | nil => intro _ _ w;contradiction
  | cons a l ih =>
    by_cases e : 0<a.2.2.1
    · rw [(touch_head g0 d0 pool π x time b a l e).2]
      intro y jobs eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      dsimp only
      rw [frame_stations]
      exact ⟨initial.tail,(first_advance f strict initial fund e π (time+d0.d x a.1)).remaining⟩
    · have z : a.2.2.1=0 := by have := (initial _ (.head _)).2;grind
      let v : Leg Y0 := ((x,time,false,sizeOfList (a::l),b,0),a)
      have u : light v=true := decide_eq_true e
      have w := empty_frame g0 d0 pool π x time b a l e
      rw [w]
      dsimp only
      rw [List.dropWhile_cons_of_pos u]
      exact ih initial.tail (fund.skip z) a.1 _

end OnlineRTSP.HeadRule

