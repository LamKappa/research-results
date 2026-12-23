import Candidate.AccountWidth
import Candidate.VisitBound
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

/-- M depends only on static data. Quotes are uniformly small for every snapshot. -/
structure Scale {V : Type} [DecidableEq V] (d : Space V) (pool : List V) (M : Nat) : Prop where
  large : 100 ≤ M
  distances : ∀ o l, l.Nodup → width (via d o o l) ≤ M
  prices : ∀ o l π t, width (Refill.quote d pool o l π t) ≤ M

theorem Scale.widen (v : Scale d pool M) (m : M≤N) : Scale d pool N :=
  ⟨Nat.le_trans v.large m,fun o l a => Nat.le_trans (v.distances o l a) m,
    fun o l r t => Nat.le_trans (v.prices o l r t) m⟩

theorem Scale.duration (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    {plan : List V × List V} (act : Refill.Closed d o left π time
      (Refill.perform d o time S plan)) :
    width (Refill.perform d o time S plan).1 ≤ width time+width S+M+1 := by
  have care := act.2
  dsimp only [Refill.perform] at care
  rw [Drive.carry_done] at care
  have sz := v.distances o plan.1 (List.nodup_append.mp (care.symm.nodup st.active)).1
  have short := width_add time S
  have long := width_add time (via d o o plan.1)
  have eq : (Refill.perform d o time S plan).1=time+max (via d o o plan.1) S := by
    dsimp only [Refill.perform,Refill.gap];grind
  rw [eq,Rat.max_def];split <;> omega

theorem Scale.round_duration (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    (c : 0≤q) (h0 : q≤1) (π : V → Rat) (time r : Rat) :
    let z := Refill.round d pool o left q r π time
    width z.1≤width time+width q+width r+M+1 ∧ Refill.Standing pool vs z.2.2 o := by
  have a := Refill.play d o (q*r) ((st.turn d false c h0 π time).authorized st.full)
  refine ⟨?_,a.next st⟩
  refine Nat.le_trans (v.duration st a) ?_
  have := width_mul q r;omega

theorem Scale.padded (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    {e : Refill.Episode V} (act : Refill.Closed d o left π time e) :
    width (Refill.finishHere d o π e).1 ≤ width e.1+M+1 := by
  have sz := v.distances o e.2.2 (act.next st).active
  have := width_add e.1 (via d o o e.2.2)
  rw [Refill.finishHere];split <;> first | omega | (dsimp only;omega)

end OnlineRTSP.Listing

