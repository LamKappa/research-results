import RP.Tempo.Rounding
namespace Tempo
open QCode Finset R85 R85.Net R85.Orders
section
variable {V E D : Type} [DecidableEq E] [QCode V] [QCode D] [QCode E]
    [Fintype E] [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq D]

omit [DecidableEq E] [QCode V] [QCode D] [QCode E] [Fintype E] [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq D] in
theorem cheapest_eq (g : Net V E D) (l : List (Finset E)) (F : Finset E) :
    l.foldr (best g.bill) F=g.cheapestOf F l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih,Net.cheapestOf];rfl

noncomputable def pickup (g : Net V E D) (P : Finset E) (t : Slot) :=
  (Orders.menu g P (g.ordinary (order E) P) (row g (order E) P)).purchase t
noncomputable def roundRun (g : Net V E D) (n : ℕ) (P : Finset E) :=
  (schedule g (order E)).run g n P
theorem round_step (g : Net V E D) (n : ℕ) (P : Finset E) :
    roundRun g (n+1) P =
      g.cheapestOf (row g (order E) P).stop (List.ofFn fun t : Slot =>
        pickup g P t ∪ roundRun g n (P ∪ pickup g P t)) := by
  rw [roundRun,R85.Program.run];rfl
end
end Tempo

namespace Tempo
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R85.Pack R85.Orders R85.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}


omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.cheapest (hg : Given m x g)
    {l : ∀ i,List (Finset (E i))} (hl : Ready m x l) (hf : Ready m x F) :
    Ready m x (fun i => (g i).cheapestOf (F i) (l i)) := by
  have hb := (Capped.field hg.edges).tame (l:=l) (v:=F)
    (f:=fun i => best (g i).bill) (fun _ _ _ => trivial)
  refine (hl.induct hf hb ?_).change fun i => cheapest_eq ..
  intro J j y r a b ha hb _
  exact (((hg.via r).bill ha).ratLt ((hg.via r).bill hb)).ite ha hb

omit [(i : I) → DecidableEq (D i)] in
theorem Given.ordinary (hg : Given m x g) (hp : Ready m x P) :
    Ready m x (fun i => (g i).ordinaryOut (order (E i)) (P i)) :=
  ((hg.ordinaryData hp).replay (Ready.vac m x E)).change
    fun _ => by rw [empty_union];rfl

theorem Given.pickup (hg : Given m x g) (hp : Ready m x P) (ht : Ready m x t) :
    Ready m x (fun i => Tempo.pickup (g i) (P i) (t i)) :=
  (hg.ordinaryData hp).purchase (hg.row hp) ht

theorem Given.levelRun (hg : Given m x g) (hp : Ready m x P) (n : ℕ) :
    Ready m x (fun i => roundRun (g i) n (P i)) := by
  induction n generalizing I with
  | zero => exact hg.ordinary hp
  | succ n ih =>
    let f := fun (i : I) (t : Slot) => Tempo.pickup (g i) (P i) t ∪
      roundRun (g i) n (P i ∪ Tempo.pickup (g i) (P i) t)
    have ht : Ready m x (fun i => List.ofFn (f i)) := by
      apply (Meter.fixed m x slots).ofFn
      intro J j y r t ht
      have h₁ := hg.via r
      have he := h₁.pickup (hp.via r) ht
      exact he.union (ih h₁ ((hp.via r).union he))
    exact (hg.cheapest ht (hg.row hp).register.proj1).change fun i => (round_step ..).symm

omit [(i : I) → DecidableEq (D i)] in
theorem Given.finish (hg : Given m x g) (hf : Ready m x F) :
    Ready m x (fun i => (g i).finish (order (E i)) (F i)) :=
  hg.possible.ite (hg.prune hg.edges.serial (hg.free.union hf)).some (Ready.none ..)

theorem Given.deep (hg : Given m x g) :
    Ready m x (fun i => Orders.output (g i)) :=
  hg.finish (hg.levelRun hg.free R85.depth)

theorem Given.solve (hg : Given m x g) :
    Ready m x (fun i => Solver.solve (g i)) :=
  hg.possible.ite ((hg.guard hg.edges.serial).ite (hg.pre hg.edges.serial).some hg.deep)
    (Ready.none ..)

end Tempo
