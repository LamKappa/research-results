import Candidate.Offline2087.Coarse
import Candidate.Offline2087.RecursionCode
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Island
open scoped Offline2087.Program

structure Code {I : Type} (n : I → Nat) (s : I → Expr) (C V : I → Type)
    [∀ i, Codec (C i)] [∀ i, Codec (V i)] [∀ i, Program.Indexed (V i)]
    (b : ∀ i, Region (C i) (V i)) : Prop where
  ctx : Ctx n s C V (fun i => (b i).f)
  area : Calc n s (fun i => (b i).area)
  p : Calc n s (fun i => (b i).p)
  pin : Calc n s (fun i => (b i).pin)
namespace Code
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [ix : ∀ i, Program.Indexed (V i)]
    {f : ∀ i, Field (C i) (V i)} {S T : ∀ i, Side (V i)} {g h : ∀ i, Routes (C i) (V i)}
    {p : ∀ i, Post (C i) (V i)} {u : ∀ i, C i} {x : ∀ i, V i} {N : I → Nat}
    {R : ∀ i, List (Routes (C i) (V i))} {r : ∀ i, Book (C i) (V i)}
    {P : ∀ i, Query (C i) (V i)} {D : ∀ i, Methods (C i) (V i)}
    {k : ∀ i, StateKey (C i) (V i)} {l : ∀ i, List (Side (V i))}
    {b : ∀ i, Region (C i) (V i)} {v : ∀ i, V i} {q : ∀ i, Post (C i) (V i)}
    {money : I → List Nat} {w : ∀ i, Paint (C i) (V i)} {B : I → Nat}
    {j : ∀ i, C i} {m : ∀ i, Graph (V i)}


omit dc fc dv fv in
theorem pull (h : Code n s C V b) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Code (fun j => n (k j)) y (fun j => C (k j)) (fun j => V (k j)) (fun j => b (k j)) :=
  ⟨h.ctx.pull k ctx,h.area.pull k ctx,h.p.pull k ctx,h.pin.pull k ctx⟩

omit dc fc dv fv in
theorem cut (h : Code n s C V b) (P : I → Prop) :
    Code (fun i : {i // P i} => n i.val) (fun i => s i.val)
      (fun i => C i.val) (fun i => V i.val) (fun i => b i.val) :=
  h.pull Subtype.val (PT.id (h.p.input.reindex Subtype.val))

omit dc fc dv fv in
theorem center (h : Code n s C V b) : Calc n s (fun i => (b i).center) := h.pin.snd

omit dc fc dv fv in
theorem portals (h : Code n s C V b) : Calc n s (fun i => (b i).portals) :=
  h.p.map (fun _ => Prod.snd) (fun x _ => x.snd)

omit dc fc in
theorem far (h : Code n s C V b) : Calc n s (fun i => (b i).far) := by
  apply (h.ctx.land h.area).cheapest h.center
    (c:=fun i x => -(b i).f.d.d (b i).center x)
  intro J y k v ctx q
  have u := (h.ctx.metric.pull k ctx).atArg ((h.center.pull k ctx).pair q)
  exact u.use.ratNeg.calc

omit dc fc in
theorem radius (h : Code n s C V b) : Ready n s (fun i => (b i).D) :=
  (h.pin.code.const (2:Rat)).ratMul (h.ctx.metric.atArg (h.center.pair h.far)).use

omit dc fc in
theorem terms (h : Code n s C V b) : Calc n s (fun i => (b i).terms) := by
  have r := h.far.cons h.portals
  exact h.ctx.points.data.filter (fun i x => decide (x∈(b i).far::(b i).portals))
    (fun v ctx => v.member (r.pull Visit.i ctx))

omit dc fc in
theorem shadows (h : Code n s C V b) : Calc n s (fun i => (b i).shadows) :=
  h.ctx.points.data.filter (fun i x => !(b i).area x) (fun v ctx =>
    (((Program.unmask h.area).pull Visit.i ctx).atArg v).use.not)

omit dc fc in
theorem project (h : Code n s C V b) (x : Calc n s v) :
    Calc n s (fun i => (b i).project (v i)) :=
  Calc.ifThen ((Program.unmask h.area).atArg x).use x h.center

omit dc fc in
theorem spine (h : Code n s C V b) : Calc n s (fun i => (b i).spine) :=
  h.ctx.points.spanning h.terms h.center h.ctx.metric

omit dc fc in
theorem tree (h : Code n s C V b) : Calc n s (fun i => (b i).tree) :=
  h.spine.append (h.shadows.map (fun i => Prod.mk (b i).center)
    (fun v ctx => (h.center.pull Visit.i ctx).pair v))

theorem marks (h : Code n s C V b) : Apply n s (fun i => (b i).marks) := by
  intro J y k x ctx u
  have code := h.pull k ctx
  have t := code.pin.fst.eq u
  have nil : Calc (fun j => n (k j)) y (fun j => ([] : List (V (k j)))) := PT.const u.input .tip
  exact ((select_code code.p u).append (Calc.ifThen t code.shadows nil)).same
    (fun _ => by simp only [Region.marks,decide_eq_true_eq,pins])

theorem live (h : Code n s C V b) : Apply n s (fun i => (b i).live) :=
  fun ⦃_ _⦄ k _ ctx v => ((h.marks.pull k ctx).atArg v).empty.not.calc

theorem anchor (h : Code n s C V b) : Apply n s (fun i => (b i).anchor) :=
  fun ⦃_ _⦄ k _ ctx v => ((h.marks.pull k ctx).atArg v).headD (h.center.pull k ctx)

theorem origin (h : Code n s C V b) : Calc n s (fun i => (b i).origin) := by
  have l := h.ctx.colors.data.masked h.live
  exact l.cheapest (l.headD h.pin.fst) (c:=fun i j => (rank (b i).f j:Rat))
    (fun ⦃_ _⦄ k _ ctx v => ((h.ctx.pull k ctx).rank v).ofNat.calc)

theorem late (h : Code n s C V b) : Calc n s (fun i => (b i).late) := by
  have l := h.ctx.colors.data.masked h.live
  exact l.cheapest h.pin.fst (c:=fun i j => -(rank (b i).f j:Rat))
    (fun ⦃_ _⦄ k _ ctx v => ((h.ctx.pull k ctx).rank v).ofNat.ratNeg.calc)

theorem first (h : Code n s C V b) : Apply n s (fun i => (b i).first) := by
  intro J y k v ctx x
  have u := h.pull k ctx
  have low := u.ctx.rank (u.ctx.due.atArg x)
  have l := u.ctx.colors.data.filter (fun j => (b (k j)).possible (v j))
    (fun j c => ((u.live.pull Visit.i c).atArg j).use.and
      ((low.pull Visit.i c).le ((u.ctx.pull Visit.i c).rank j)))
  have pick := l.cheapest (l.headD u.pin.fst) (c:=fun j t => (rank (b (k j)).f t:Rat))
    (fun ⦃_ _⦄ z _ c t => ((u.ctx.pull z c).rank t).ofNat.calc)
  exact Calc.ifThen ((Program.unmask u.area).atArg x).use pick u.pin.fst

end Code
end Offline2087.Blocks.Region
