import RP.SF167.TimeBoundedHistory
import RP.SF167.Quick

namespace Tempo
open QCode Finset R67
theorem rev_append {α : Type} (l : List α) :
    l.foldr (fun a b => b ++ [a]) [] = l.reverse := by
  induction l <;> simp [*]

theorem Ready.reverse {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : Scale} {x : I → Word} {l : ∀ i,List (A i)} (hl : Ready m x l) :
    Ready m x (fun i => (l i).reverse) := by
  have hb := Tame.sub hl (fun _ a b => b ++ [a])
    (by intro i t;rw [rev_append,List.length_reverse])
    (by intro i t v;rw [rev_append,List.mem_reverse];exact id)
  exact (hl.induct (Ready.nil m x A) hb (fun _ _ _ ha hb _ =>
    hb.append (ha.cons (Ready.nil ..)))).change fun _ => rev_append _

theorem Ready.erase {I : Type} {A : I → Type} [∀ i,QCode (A i)] [∀ i,DecidableEq (A i)]
    {m : Scale} {x : I → Word} {S : ∀ i,Finset (A i)} {a : ∀ i,A i}
    (h : Ready m x S) (ha : Ready m x a) :
    Ready m x (fun i => (S i).erase (a i)) :=
  (h.diff ha.singleton).change fun _ => by ext;simp [and_comm]
end Tempo

namespace Tempo.Sweep
open QCode Finset R67 Function
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
 (g : Net V E D) (es : List E)

def strip (e : E) (H : Finset E) :=
  if g.serves (H.erase e) then H.erase e else H

omit [DecidableEq V] [Fintype V] in
theorem strip_all (l : List E) (H : Finset E) :
    l.reverse.foldr (strip g) H = g.prune l H := by
  induction l generalizing H with
  | nil => rfl
  | cons e l ih =>
    rw [List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,ih,Net.prune];rfl

def undo (B : Finset E) (z : Line E) (H : Finset E) :=
  g.restore (B ∪ z.1) z.2.1 H

omit [DecidableEq V] [Fintype V] in
theorem undo_all (h : History E) (P B : Finset E) (t : ℚ) :
    (report h P t).foldr (undo g B) ∅ = g.replay h (B ∪ P) := by
  induction h generalizing P t with
  | done => rfl
  | tick e u h ih =>
    rw [report,List.foldr_cons,ih,Net.replay,union_insert,undo]

theorem duration (h : History E) (P : Finset E) (t : ℚ) :
    ((report h P t).map (fun a => a.2.2.2*((g.active a.1).card:ℚ))).sum =
      g.volume h P := by
  induction h generalizing P t with
  | done => rfl
  | tick e u h ih =>
    rw [report,List.map_cons,List.sum_cons,ih,Net.volume]

end Tempo.Sweep
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}


omit [(i : I) → DecidableEq (D i)] in
theorem Given.prune (hg : Given m x g) (hl : Ready m x es) (hp : Ready m x P) :
    Ready m x (fun i => (g i).prune (es i) (P i)) := by
  have ht : Tame m x P (fun i => (es i).reverse) (fun i => Sweep.strip (g i)) :=
    (Capped.field hg.edges).tame (fun _ _ _ => trivial)
  exact (hl.reverse.induct hp ht (fun r _ _ he hq _ =>
    ((hg.via r).serves (hq.erase he)).ite (hq.erase he) hq)).change
    fun _ => Sweep.strip_all ..

structure Public (m : Scale) (x : I → Word) (g : ∀ i,Net (V i) (E i) (D i))
    (P : ∀ i,Finset (E i)) (h : ∀ i,History (E i)) : Prop where
  graph : Given m x g
  prior : Ready m x P
  trace : Ready m x (fun i => Sweep.report (h i) (P i) 0)

omit [(i : I) → DecidableEq (D i)] in
theorem Given.atPrefix (hg : Given m x g) (hp : Ready m x P) (hl : Ready m x es) :
    Public m x g P (fun i => (g i).ordinary (es i) (P i)) :=
  ⟨hg,hp,hg.history hp hl⟩

namespace Public
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] in
theorem via (hh : Public m x g P h) (r : Refines m x y j) :
    Public m y (fun i => g (j i)) (fun i => P (j i)) (fun i => h (j i)) :=
  ⟨hh.graph.via r,hh.prior.via r,hh.trace.via r⟩

omit [(i : I) → DecidableEq (D i)] in
theorem replay (hh : Public m x g P h) (hf : Ready m x F) :
    Ready m x (fun i => (g i).replay (h i) (F i ∪ P i)) := by
  have ht : Tame m x (fun _ => ∅) (fun i => Sweep.report (h i) (P i) 0)
      (fun i => Sweep.undo (g i) (F i)) :=
    (Capped.field hh.graph.edges).tame (fun _ _ _ => trivial)
  refine (hh.trace.induct (Ready.vac m x E) ht ?_).change (fun _ => Sweep.undo_all ..)
  intro J j y r z A hz ha _
  have hb := (hf.via r).union hz.proj1
  exact ((hh.graph.via r).complete hb ha).ite ha (hz.proj2.proj1.insert ha)

omit [(i : I) → DecidableEq (D i)] in
theorem volume (hh : Public m x g P h) :
    Ready m x (fun i => (g i).volume (h i) (P i)) := by
  have ht := hh.trace.map
    (fun i a => a.2.2.2*((((g i).active a.1).card):ℚ))
    (fun r _ ha _ => ha.proj2.proj2.proj2.mul ((hh.graph.via r).active ha.proj1).card.coe)
  exact ht.sum.change fun _ => Sweep.duration ..
end Public

omit [(i : I) → DecidableEq (D i)] in
theorem Given.pre (hg : Given m x g) (hl : Ready m x es) :
    Ready m x (fun i => Solver.pre (g i) (es i)) := by
  have ho := (hg.atPrefix hg.free hl).replay (Ready.vac m x E)
  apply hg.prune hl
  apply hg.free.union
  exact ho.change fun _ => by rw [empty_union];rfl

omit [(i : I) → DecidableEq (D i)] in
theorem Given.guard (hg : Given m x g) (hl : Ready m x es) :
    Judge m x (fun i => Solver.passes (g i) (es i)=true) :=
  ((hg.bill (hg.pre hl)).ratLe
    ((Ready.fixed m x R67.r).mul (hg.atPrefix hg.free hl).volume)).iff
      fun _ => decide_eq_true_iff.symm
end Tempo
