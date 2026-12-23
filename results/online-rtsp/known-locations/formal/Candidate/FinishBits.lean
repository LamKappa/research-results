import Candidate.VisitCost
import Candidate.FinishRide
namespace OnlineRTSP.Drive
open Network
variable {V : Type} {d : Space V} {r r' : V → Rat} {o x y z : V}
    {t u v w h : Rat} {s a b c : Script V} {l m : List V}


def rush : Stops V := fun _ x t => (0,[doJob t x])
def pause : Stops V := fun r x t => (max t (r x)-t,[doJob (max t (r x)) x])

theorem delivered_now (d : Space V) (r : V → Rat) (o x : V) (t : Rat) (l : List V) :
    (travel d o rush r x t l).2.1=carry d o x t l := by
  induction l generalizing x t with
  | nil => rfl
  | cons y l ih =>
    dsimp only [travel,carry,rush,List.cons_append,List.nil_append]
    rw [Rat.add_zero,ih]

theorem delivered_later (d : Space V) (r : V → Rat) (o x : V) (t : Rat) (l : List V) :
    ((travel d o pause r x t l).1,(travel d o pause r x t l).2.1)=finishAt d r o x t l := by
  induction l generalizing x t with
  | nil => rfl
  | cons y l ih =>
    let b := max (t+d.d x y) (r y)
    have j := ih y b
    have e : t+d.d x y+(b-(t+d.d x y))=b := by grind
    dsimp only [travel,finishAt,pause,List.cons_append,List.nil_append]
    unfold b at e j;rw [e,←j]

end OnlineRTSP.Drive
namespace OnlineRTSP.Bit
open Drive Network Stack
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {d : ∀ i, Space (V i)} {r : ∀ i, V i → Rat} {f : ∀ i, Drive.Stops (V i)}
    {q : ∀ i, Drive.ScanState (V i)} {budget : I → Nat} {time : I → Rat}


omit dv fv in
theorem Pool.carry (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (root : Calc n s o) (start : Calc n s x) (clock : Ready n s time) (line : Calc n s l) :
    Calc n s (fun i => Drive.carry (d i) (o i) (x i) (time i) (l i)) := by
  let r : ∀ i, V i → Rat := fun _ _ => 0
  let f : ∀ i, Drive.Stops (V i) := fun _ => rush
  have plan : Apply n s (fun i => station (f i) (r i)) :=
    fun ⦃_ _⦄ _ _ ctx v => (ctx.const (0:Rat)).calc.pair
      ((v.snd.pair (v.fst.pair (ctx.const true).calc)).singleton)
  have a := base.withCosts (f:=f) (r:=r) metric plan (Bounded.const _ (OnlineRTSP.width 0))
    (fun _ _ _ => Nat.le_refl _) root start clock line
  exact a.snd.fst.same (fun i => delivered_now (d i) (r i) (o i) (x i) (time i) (l i))

omit dv fv in
theorem Pool.finishAt (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (start : Calc n s x) (clock : Ready n s time)
    (line : Calc n s l) :
    Calc n s (fun i => Drive.finishAt (d i) (r i) (o i) (x i) (time i) (l i)) := by
  let f : ∀ i, Drive.Stops (V i) := fun _ => pause
  have plan : Apply n s (fun i => station (f i) (r i)) := by
    intro J z p y ctx v
    have u := v.snd.use
    have t := u.ratMax (dates p _ ctx v.fst).use
    exact (t.ratSub u).calc.pair (t.calc.pair (v.fst.pair (ctx.const true).calc)).singleton
  obtain ⟨b,lim,edge⟩ := base.edgeBits metric
  have z := base.data.save dates
  have safe (i) : Growth (d i) (f i) (r i) (b i+width (Stored.save (pool i) (r i))+1) := by
    intro v y t
    have cap := edge i v y
    have len := width_add t ((d i).d v y)
    have last := Nat.le_trans (rwidth (r i y)).1 (saved_at (r i) (base.full i y))
    have e (a u : Rat) : a+(max a u-a)=max a u := by grind
    dsimp only [f,pause]
    rw [e,Rat.max_def];split <;> omega
  have j := base.itinerary (f:=f) (r:=r) metric plan ((lim.plus z.bound).plus (Bounded.const _ 1))
    safe root start clock line
  exact (j.fst.pair j.snd.fst).same (fun i => delivered_later (d i) (r i) (o i) (x i) (time i) (l i))

end OnlineRTSP.Bit
