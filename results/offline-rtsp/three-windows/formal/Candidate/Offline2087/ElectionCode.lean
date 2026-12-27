import Candidate.Offline2087.RepeatCode
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack Channel Offer

variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {c : ∀ i, Axis (C i)} {x : ∀ i, C i} {z : ∀ i, V i} {t : I → Rat}
    {g f : ∀ i, Paint (C i) (V i)} {p : ∀ i, C i → List (V i)}
    {o : ∀ i, C i → V i} {d : ∀ i, Space (V i)}
    {l : ∀ i, List (Orbit.VisitAt (V i))} {u : ∀ i, List (V i)}
    {b : ∀ i, Town (C i) (V i)}
    {q : ∀ i, Color.Fraction (C i) (V i)}
    {w : ∀ i, Offer.Walks (V i)} {tree : ∀ i, Graph (V i)}
    {cover : ∀ i, List (V i)}

    {r : ∀ i, Roll (C i) (V i)} {K : I → Nat} {a : ∀ i, Tape (V i)}
    {id : ∀ i, ArcId (V i)} {cell : I → Circle.Cell}
    {v : ∀ i, Trial (V i)}

theorem flag_code (h : Roll.Data n s C V r) (w : Calc n s a)
    (t : Ready n s cell) :
    Apply n s (fun i => flag (r i) (a i) (cell i)) := by
  have o := Orbit.dial_code h.visits
  intro J y k x ctx u
  have d := h.pull k ctx
  have z := (orientation u).snd
  have m := peak_code d.town (w.pull k ctx) z
  have c := (o.pull k ctx).phase d.length (t.pull k ctx) z
  exact ((d.start.ratLt m).and ((c.ratAdd d.start).ratLt m)).calc.same (fun j => by
    apply Bool.eq_iff_iff.mpr
    simp only [flag,Bool.and_eq_true,decide_eq_true_eq]
    rfl)

theorem branch_code (h : Roll.Data n s C V r) (w : Calc n s a)
    (t : Ready n s cell) :
    Calc n s (fun i => branch (r i) (a i) (cell i)) :=
  (w.masked (flag_code h w t)).map (fun _ => orient) (fun x _ => orientation x)

theorem reuse_code (h : Roll.Data n s C V r) (w : Calc n s a)
    (pos : ∀ i, 0<(r i).h) : Calc n s (fun i => reuse (r i) (a i)) := by
  have c := h.cells pos
  have choice : Apply n s (fun i => cost (r i) (a i)) := by
    intro J y k x ctx v
    have d := h.pull k ctx
    have b := branch_code d (w.pull k ctx) v.use
    exact ((ctx.const (2:Rat)).ratMul (b.sumOn d.town.metric)).calc
  have best := c.calc.cheapest (c.headD (c.const ((0:Rat),(0:Rat)))).calc choice
  exact best.pair ((branch_code h w best.use).append h.town.tree)

omit dc fc dv fv in
theorem toll_code (h : Roll.Data n s C V r) (u : Calc n s v) :
    Ready n s (fun i => toll (r i) (v i)) :=
  (h.start.const 2).ratMul (u.snd.sumOn h.town.metric)

theorem elected_code (h : Roll.Data n s C V r) (w : Calc n s a)
    (ok : ∀ i, (r i).Base) (pos : ∀ i, 0<(r i).h) :
    Calc n s (fun i => elected (r i) (a i)) := by
  have x := h.select ok pos
  have y := reuse_code h w pos
  exact (Calc.ifThen ((toll_code h x).ratLe (toll_code h y)) x y).same
    (fun i => by simp only [elected,decide_eq_true_eq])

theorem stored (h : Roll.Data n s C V r) (w : Calc n s a)
    (ok : ∀ i, (r i).Base) (pos : ∀ i, 0<(r i).h) :
    Apply n s (fun i => schedule (r i) (elected (r i) (a i))) := by
  have v := elected_code h w ok pos
  exact AxisData.append h.prior (Island.programs h.town.chart.points h.town.axis h.town.marks
    (h.stages v.fst.use) (v.snd.append v.snd) h.central)

theorem choose_code (h : Roll.Data n s C V r) (w : Calc n s a) (ok : ∀ i, (r i).Base) :
    Apply n s (fun i => choose (r i) (a i)) := by
  let P := fun i => (r i).s<1 ∧ 1-(r i).s≤(r i).h
  have test : Ready n s (fun i => decide (P i)) :=
    ((h.start.ratLt (h.start.const 1)).and
      (((h.start.const 1).ratSub h.start).ratLe h.length)).same (fun _ => by
        apply Bool.eq_iff_iff.mpr;simp only [P,Bool.and_eq_true,decide_eq_true_eq])
  have pos (j : {i // P i}) : 0<(r j.val).h := by
    have t := j.property;unfold P at t;grind
  exact Program.branch test (stored (h.cut P) (w.pre Subtype.val) (fun _ => ok _) pos)
    (h.cut (fun i => ¬P i)).simple

theorem unit_code (h : InputTown n s C V b) (ok : ∀ i, (b i).Ready)
    (src : Source n s V (fun i => (b i).L (q i))) (valid : ∀ i, (b i).sys.Valid (q i))
    (big : ∀ i, 36/25<(b i).extent (q i)) (k : Ready n s K) :
    Apply n s (fun i => choose (revisit (b i) (q i) (K i)) (forest (b i) (q i))) :=
  choose_code (alternate h ok src valid big k) (record_code h ok src valid big).fst.snd.fst
    (fun i => ready (ok i) (valid i) (big i) (K i))
end Offline2087.Follow
