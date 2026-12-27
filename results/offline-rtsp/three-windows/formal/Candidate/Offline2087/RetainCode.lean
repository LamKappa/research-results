import Candidate.Offline2087.AuditCode
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Island
open scoped Offline2087.Program
namespace Ctx
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [ix : ∀ i, Program.Indexed (V i)]
    {f : ∀ i, Field (C i) (V i)} {S T : ∀ i, Side (V i)} {g h : ∀ i, Routes (C i) (V i)}
    {p : ∀ i, Post (C i) (V i)} {u : ∀ i, C i} {x : ∀ i, V i} {N : I → Nat}
    {R : ∀ i, List (Routes (C i) (V i))} {r : ∀ i, Book (C i) (V i)}
    {P : ∀ i, Query (C i) (V i)} {D : ∀ i, Methods (C i) (V i)}
    {k : ∀ i, StateKey (C i) (V i)} {l : ∀ i, List (Side (V i))}


omit dc fc dv fv in
theorem cap (h : Ctx n s C V f) : Unary n s (fun i => capacity (f i)) :=
  h.supplies.unary.times (v:=fun _ => 2) (h.points.data.code.const [(),()])

omit dc fc dv fv in
theorem range (h : Ctx n s C V f) (nf : Unary n s N) :
    Calc n s (fun i => Blocks.range (f i) (N i)) :=
  ((h.cap.times nf).plus (v:=fun _ => 1) (nf.asList.const [()])).range.calc

omit dc fc dv fv in
theorem menu (h : Ctx n s C V f) (nf : Unary n s N) (M K : Nat) :
    Calc n s (fun i => Blocks.menu (f i) (N i) M K) :=
  product_code (Program.allWords h.tags K) (product_code
    (h.points.data.code.const (signatures K)).calc (Program.allWords (h.range nf) M))

theorem keep (h : Ctx n s C V f) (nf : Unary n s N) (M K : Nat) (v : Calc n s S)
    (rows : Calc n s R) : Calc n s (fun i => Blocks.keep (f i) (S i) (N i) M K (R i)) := by
  have small := rows.map (fun _ => trim) (fun x _ => trim_code x)
  apply (h.menu nf M K).flatMap (fun i q =>
    ((R i).map trim |>.find? (Blocks.matchKey (f i) (S i) q)).toList)
  intro y key ctx
  have a := h.pull Visit.i ctx
  have b := v.pull Visit.i ctx
  have t := (small.pull Visit.i ctx).find (fun j => Blocks.matchKey (f j.i) (S j.i) j.a)
    (fun g c => (a.pull Visit.i c).matchKey (b.pull Visit.i c) (key.pull Visit.i c) g)
  exact t.optionList

omit dc fc dv fv in
theorem support (h : Ctx n s C V f) {xs W : ∀ i, List (V i)}
    {v : ∀ i, V i} (l : Calc n s xs) :
    Ready n s (fun i => (Rent.Ground.mk (f i).d (xs i) (W i) (v i)).support) := by
  have u := l.graph.vector h.metric
  have t := l.graph.map (fun i e => 2*fare (f i).d e)
    (fun b c => ((c.const (2:Rat)).ratMul ((h.metric.pull Visit.i c).atArg b).use).calc)
  exact ((u.code.const (0:Rat)).cons u.use).append t.use

set_option maxHeartbeats 650000 in
omit dc fc in
theorem area (h : Ctx n s C V f) {xs W L : ∀ i, List (V i)}
    {v : ∀ i, V i} {t : I → Rat} (l : Calc n s xs) (m : Calc n s W) (q : Calc n s L)
    (u : Calc n s v) (b : Ready n s t) :
    Calc n s (fun i => (Rent.Ground.mk (f i).d (xs i) (W i) (v i)).area (L i) (t i)) := by
  apply Program.mask h.index
  intro J y k x ctx p
  have d := h.metric.pull k ctx
  have a : Apply (fun j => n (k j)) y (fun j => (f (k j)).d.d (x j)) := by
    intro K z q b m c
    have u := (d.pull q m).atArg ((p.pull q m).pair c)
    exact u
  have r := (m.pull k ctx).cheapest (u.pull k ctx) a
  have dist := (ctx.const (2:Rat)).ratMul (a.atArg r).use
  have first := p.member (l.pull k ctx)
  have last := r.member (q.pull k ctx)
  exact (first.and ((dist.ratLe (b.pull k ctx)).and last)).calc.same
    (fun j => by
      apply Bool.eq_iff_iff.mpr
      simp only [Rent.Ground.area,Bool.and_eq_true,decide_eq_true_eq]
      rfl)

omit dc fc in
theorem survey (h : Ctx n s C V f) (K : Nat) (u : Calc n s S) :
    Calc n s (fun i => Blocks.survey (f i) (S i) K) := by
  have z := h.land u
  have c := Program.allWords z (K+1)
  unfold Blocks.survey
  apply z.flatMap
  intro y v ctx
  apply (c.pull Visit.i ctx).flatMap
  intro a w t
  apply ((c.pull Visit.i ctx).pull Visit.i t).flatMap
  intro b l q
  have f₀ := ((h.pull Visit.i ctx).pull Visit.i t).pull Visit.i q
  have r := ((v.pull Visit.i t).pull Visit.i q)
  have w₀ := w.pull Visit.i q
  have x := ((z.pull Visit.i ctx).pull Visit.i t).pull Visit.i q
  have times := f₀.support (W:=fun j => j.i.a) (v:=fun j => j.i.i.a) x
  apply times.calc.map
  intro c p k
  exact (f₀.pull Visit.i k).area (x.pull Visit.i k) (w₀.pull Visit.i k)
    (l.pull Visit.i k) (r.pull Visit.i k) p.use

omit dc fc in
theorem rest {r : ∀ i, List (Side (V i))} (a : Ctx n s C V f) (u : Calc n s T)
    (v : Calc n s r) : Calc n s (fun i => Blocks.rest (T i) (r i)) := by
  apply Program.mask a.index
  intro J y k x ctx p
  have select := ((Program.unmask u).pull k ctx).atArg p
  have inside :=  (v.pull k ctx).any (fun j b => b (x j))
    (fun b t => ((Program.unmask b).atArg (p.pull Visit.i t)).use)
  exact (select.use.and inside.not).calc
end Ctx
end Offline2087.Blocks
