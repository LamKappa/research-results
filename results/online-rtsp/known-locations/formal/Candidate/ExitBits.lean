import Candidate.SequenceBits
namespace OnlineRTSP.Bit
open Stack Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}
variable {R q B cost bill : I → Rat} {st : ∀ i, List (V i × Rat)} {at0 : I → Rat}

variable {live left early : ∀ i, List (V i)} {kind : I → Bool}

variable {r : ∀ i, V i → Rat} {time part H W shift alpha : I → Rat}
    {ep : ∀ i, Refill.Episode (V i)} {jour : ∀ i, Refill.Tour (V i)}

variable {reads : I → List Refill.Check}

omit dv fv in
theorem Pool.payWhole (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (action : Calc n s ep) :
    Calc n s (fun i => Refill.finishHere (d i) (o i) (r i) (ep i)) := by
  have tail := action.snd.snd
  have present := tail.every (test:=fun i x => decide (r i x ≤ (ep i).1))
    (fun ⦃_ _⦄ p x ctx v => ((dates p x ctx v).use.ratLe (action.fst.use.pull p ctx)).calc)
  have order := base.carry metric root root action.fst.use tail
  have t := action.fst.use.ratAdd (base.via root root tail metric)
  have empty : Calc n s (fun i => ([] : List (V i))) := PT.const action.input .tip
  exact Calc.ifThen present (t.calc.pair ((action.snd.fst.append order).pair empty)) action

theorem Pool.exitVisit (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (dates : Apply n s r) (root : Calc n s o) (jobs : Calc n s left) (now : Ready n s time)
    (share : Ready n s q) (coeff : Ready n s alpha) (size : Ready n s B) :
    Calc n s (fun i => Refill.run (d i) (pool i) (o i) (left i)
      (q i) (alpha i) (B i) (r i) (time i)) := by
  have played := base.depart metric dates root jobs now share coeff size
  exact (base.payWhole metric dates root played.fst).pair played.snd

theorem read_peak (l : List Rat) (h : Rat) :
    (h::l).foldr max 0=l.foldr max (max 0 h) := by
  apply Rat.le_antisymm
  · rw [Route.Tariff.maxFold]
    have v := (Route.Tariff.maxFold l (max 0 h) (l.foldr max (max 0 h))).mp Rat.le_refl
    rw [List.forall_mem_cons];grind
  · rw [Route.Tariff.maxFold]
    have v := (Route.Tariff.maxFold (h::l) 0 ((h::l).foldr max 0)).mp Rat.le_refl
    rw [List.forall_mem_cons] at v;grind

theorem Calc.updated (h : Ready n s H) (spend : Ready n s B) (price : Ready n s W)
    (input : Calc n s reads) :
    Ready n s (fun i => Refill.keepCredit (H i) (B i) (W i) (reads i)) := by
  have vals := input.map (fun i v => v.1+v.2.2-B i) (fun v ctx =>
    ((v.fst.use.ratAdd v.snd.snd.use).ratSub (spend.pull Visit.i ctx)).calc)
  have raw := ((h.ratAdd price).ratSub spend).cons vals.use
  exact raw.peak.same (fun i => by rw [List.foldl_reverse];exact read_peak _ _)

theorem Calc.blended (size : Ready n s B) (price : Ready n s W) (share : Ready n s q)
    (a : Ready n s alpha) (input : Calc n s reads) :
    Ready n s (fun i => Refill.reportCost (B i) (W i) (q i) (alpha i) (reads i)) := by
  have w := price.ratMin size
  have e := a.ratDiv (a.const 64)
  have p := ((a.const 1).ratSub e).fixedPow 32
  have z := share.firstRatio p (w.ratDiv size)
  have read := input.sumOn (f:=fun i v => 2*(alpha i/64)*v.2.2) (fun ⦃_ _⦄ k _ ctx v =>
    (((ctx.const 2).ratMul (e.pull k ctx)).ratMul v.snd.snd.use).calc)
  have sum := (((a.const 2).ratMul z).ratMul w).ratAdd read
  exact ((a.ratEq (a.const 0)).ite (share.pieceRate.ratMul w) sum).same
    (fun _ => by simp only [Refill.reportCost,Refill.blended,Refill.pastPrice,Refill.power,decide_eq_true_eq])

end OnlineRTSP.Bit
