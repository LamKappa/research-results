import Candidate.Offline2087.Rounds
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Island
open scoped Offline2087.Program

section Basic
variable {I : Type} {n : I → Nat} {s : I → Expr} {A B : I → Type}
    [ca : ∀ i, Codec (A i)] [cb : ∀ i, Codec (B i)]
    {l : ∀ i, List (A i)} {t : ∀ i, List (B i)}

theorem every (h : Calc n s l) (p : ∀ i, A i → Bool)
    (step : ∀ {z : Visit l → Expr},
        Calc (fun j => n j.i) z (fun j => j.a) →
        Ready (fun j => n j.i) z (fun j => s j.i) →
        Ready (fun j => n j.i) z (fun j => p j.i j.a)) :
    Ready n s (fun i => (l i).all (p i)) :=
  (h.any (fun i x => !(p i x)) (fun a c => (step a c).not)).not.same (fun i => by
    apply Bool.eq_iff_iff.mpr
    have q (b : Bool) : (!b)=true ↔ b=false := by cases b <;> decide
    simp only [q,List.any_eq_false,List.all_eq_true];grind)

theorem product_code (a : Calc n s l) (b : Calc n s t) :
    Calc n s (fun i => product (l i) (t i)) := by
  apply a.flatMap (fun i x => (t i).map (Prod.mk x))
  intro y x ctx
  exact (b.pull Visit.i ctx).map (fun j => Prod.mk j.a)
    (fun v c => (x.pull Visit.i c).pair v)

variable [da : ∀ i, DecidableEq (A i)] [fa : ∀ i, Faithful (A i)]
theorem trim_code (a : Calc n s l) : Calc n s (fun i => trim (l i)) := by
  let F := fun (i : I) (r : List (A i)) => trim r.reverse
  have z : Calc n s (fun i => F i []) := PT.const a.input .tip
  let v := fun i => (l i).reverse
  have t : Calc n s (fun i => F i (v i)) := by
    apply a.reverse.scan F z
    · apply (a.bound.reindex Visit.i).le
      intro j
      have eq : l j.i=j.rest.reverse++j.a::j.prev.reverse := by
        have y := congrArg List.reverse j.eq
        simpa only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
          List.singleton_append] using y
      have u : j.prev.reverse.Sublist (l j.i) := by
        rw [eq];exact (List.Sublist.cons j.a (List.Sublist.refl _)).trans (List.sublist_append_right ..)
      exact sub_width ((trim_sub _).trans u)
    · intro y x h _
      have g := h.erase x
      exact (Calc.ifThen (x.member g) g (x.cons h)).same (fun j => by
        simp only [F,List.reverse_append,List.reverse_singleton,List.singleton_append,
          trim,decide_eq_true_eq])
  exact t.same (fun _ => by simp [F,v])

theorem select_code {u : ∀ i, A i} {x : ∀ i, List (A i × B i)}
    (w : Calc n s x) (q : Calc n s u) :
    Calc n s (fun i => select (x i) (u i)) :=
  (w.filter (fun i v => decide (v.1=u i))
    (fun v ctx => v.fst.eq (q.pull Visit.i ctx))).map (fun _ => Prod.snd) (fun v _ => v.snd)
end Basic

structure Ctx {I : Type} (n : I → Nat) (s : I → Expr) (C V : I → Type)
    [∀ i, Codec (C i)] [∀ i, Codec (V i)] [∀ i, Program.Indexed (V i)]
    (f : ∀ i, Field (C i) (V i)) : Prop where
  points : Pool n s (fun i => (f i).vs)
  colors : Pool n s (fun i => (f i).labels)
  index : Program.Universe n s V
  due : Apply n s (fun i => (f i).due)
  metric : Apply n s (fun i => fare (f i).d)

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
theorem pull (h : Ctx n s C V f) {J : Type} {y : J → Expr} (k : J → I)
    (ctx : Ready (fun j => n (k j)) y (fun j => s (k j))) :
    Ctx (fun j => n (k j)) y (fun j => C (k j)) (fun j => V (k j)) (fun j => f (k j)) :=
  ⟨h.points.pull k ctx,h.colors.pull k ctx,h.index.pull k ctx,h.due.pull k ctx,h.metric.pull k ctx⟩

omit dc fc dv fv in
theorem supplies (h : Ctx n s C V f) :
    Pool n s (fun i => Blocks.supplies (f i)) :=
  ⟨product_code h.colors.data h.points.graph.data,
    fun i _ => pair_mem.mpr ⟨h.colors.full i _,h.points.graph.full i _⟩⟩

omit dc fc dv fv in
theorem tags (h : Ctx n s C V f) : Calc n s (fun i => Blocks.tags (f i)) :=
  product_code h.colors.data h.points.data

omit dc fc in
theorem land (h : Ctx n s C V f) (p : Calc n s S) : Calc n s (fun i => Blocks.land (f i) (S i)) :=
  h.points.data.masked (Program.unmask p)

omit dv fv in
theorem rank (h : Ctx n s C V f) (a : Calc n s u) :
    Ready n s (fun i => Blocks.rank (f i) (u i)) :=
  (Program.indexBits h.colors.data a).value

end Ctx
end Offline2087.Blocks
