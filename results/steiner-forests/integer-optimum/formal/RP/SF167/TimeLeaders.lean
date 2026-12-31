import RP.SF167.TimeGreedy
namespace Tempo.Rebate
open QCode R67 R67.Net Finset
variable {V E D : Type} [Fintype V] [DecidableEq V] [QCode V] [QCode E]
    [DecidableEq E] {g : Net V E D} {P F : Finset E} {S A : Finset V}
    {d : Chart} {m : Scale} {p : V → ℚ} {w : E → ℚ} {a b : V} {k n : ℕ}


noncomputable def restore (g : Net V E D) (u : Sweep.Line E)
    (z : Finset V × (V → ℚ)) :=
  let S := Track.representatives g u.1 z.1
  (S,payNow u.2.2.2 S z.2)

omit [QCode E] in
theorem restore_eq (g : Net V E D) (h : History E) (P : Finset E) (t : ℚ) :
    (Sweep.report h P t).foldr (restore g) (∅,fun _ => 0) = Track.read g h P := by
  induction h generalizing P t with
  | done => rfl
  | tick e u h ih => rw [Sweep.report,List.foldr_cons,ih,Track.read];rfl

omit [QCode E] in
theorem final_eq (h : History E) (P : Finset E) (t : ℚ) :
    P ∪ ((Sweep.report h P t).map (fun a => a.2.1)).toFinset = finalIds h P := by
  induction h generalizing P t with
  | done => simp [Sweep.report,finalIds]
  | tick e u h ih =>
    rw [Sweep.report,List.map_cons,List.toFinset_cons,finalIds,← ih _ (t+u)]
    ext
    simp

omit [QCode E] in
theorem restore_size (g : Net V E D) (l : List (Sweep.Line E))
    (h : ∀ z ∈ l,d.accepts m (2*z.2.2.2)) (v : V) :
    d.covers m l.length ((l.foldr (restore g) (∅,fun _ => 0)).2 v) := by
  induction l with
  | nil => exact Chart.covers.zero _ _ _
  | cons a l ih =>
    rw [List.foldr_cons,List.length_cons]
    dsimp only [restore,payNow]
    refine (ih fun _ he => h _ (List.mem_cons_of_mem _ he)).add ?_
    split
    · exact (h _ List.mem_cons_self).one
    exact Chart.covers.zero _ _ _

end Tempo.Rebate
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

open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

open Rebate

theorem Ready.constantTable {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,Fintype (A i)] {b : ∀ i,B i}
    (hu : Ready m x (fun i => (univ:Finset (A i)))) (hb : Ready m x b) :
    Ready m x (fun i (_ : A i) => b i) :=
  hu.table fun ⦃_ _ _⦄ r _ _ => hb.via r

namespace Public
variable (hh : Public m x g P h)
include hh

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] in
theorem terminal : Ready m x (fun i => finalIds (h i) (P i)) :=
  (hh.prior.union (hh.trace.map (fun _ a => a.2.1)
    (fun _ _ ha _ => ha.proj2.proj1)).toSet).change fun _ => final_eq ..

omit [(i : I) → DecidableEq (D i)] in
theorem refund :
    Ready m x (fun i => Track.read (g i) (h i) (P i)) := by
  have hl := hh.trace
  have hu := hh.graph.points
  have ht := hl.map (fun _ a => 2*a.2.2.2) fun _ _ ha _ =>
    (Ready.fixed _ _ (2:ℚ)).mul ha.proj2.proj2.proj2
  obtain ⟨d,hd,he⟩ := ht.numbers
  have hr := Capped.covers (x:=x) (m:=m) hd hl.lengthBound
  have hw := ((Capped.field hu).pair (Capped.table hu hr)).tame
    (f:=fun i => Rebate.restore (g i)) (l:=fun i => Sweep.report (h i) (P i) 0)
    (v:=fun i => (∅,fun _ => 0))
    (fun i l e => ⟨trivial,fun v => (restore_size (d:=d i) (m:=m) (g i) l
      (fun u ha => he i _ (List.mem_map_of_mem (e.subset ha))) v).more e.length_le⟩)
  have hz := (Ready.vac m x V).zip (hu.constantTable (Ready.fixed _ _ (0:ℚ)))
  refine (hl.induct hz hw ?_).change (fun _ => restore_eq ..)
  intro J j y r z v ht hv _
  have hS := (hh.graph.via r).leaders ht.proj1 hv.proj1
  apply hS.zip
  apply (hu.via r).table
  intro K k u o a ha
  have hq := (hu.via (r.comp o)).readTable (hv.proj2.via o) ha
  exact hq.add ((ha.setMem (hS.via o)).ite
    ((Ready.fixed _ _ (2:ℚ)).mul (ht.proj2.proj2.proj2.via o)) (Ready.fixed ..))

end Public
end Tempo
