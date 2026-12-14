import ST.Radius
/-! A legal request has an affordable response in the *actual* finite
neighborhood. Repeated empty projected records can be merged. -/
namespace ST
open KSum Physical BT Structure

theorem insert_cost {X : Type} [DecidableEq X] (T : Finset X) (p : X → ℝ)
    (x : X) (h : 0 ≤ p x) :
    (∑ y ∈ insert x T, p y) ≤ p x + ∑ y∈T,p y := by
  by_cases k : x∈T
  · rw [Finset.insert_eq_of_mem k];exact le_add_of_nonneg_left h
  rw [Finset.sum_insert k]

theorem image_cost {X Y : Type} [DecidableEq Y] (S : Finset X) (p : Y → ℝ)
    (f : X → Y) (h : ∀ x, 0 ≤ p (f x)) :
    (∑ y∈S.image f,p y) ≤ ∑ i∈S,p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.image_insert,Finset.sum_insert hx]
    exact (insert_cost _ _ _ (h x)).trans (add_le_add_right ih _)

namespace Rack
variable {A Q V E : Type} [DecidableEq A] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
    [Fintype A] [Fintype Q] [Fintype V]
    {s : State V E} {g : Problem V E} {r : Rack A Q V}
    {D U : Finset (V×V)} {j : Atom V E} {y : A → Item Q}
    {p : V × V → ℝ}

theorem Index.drop (h : Index g s r) (good : g.Good) (u : Matches g r p)
    (jn : j ∈ g.menu Q) (sub : D⊆edges s)
    (adj : ∀ a, g.Repriced (r.item a) (r.pos a) (r.kept D a) (y a))
    (ok : ∀ a, g.Attached (y a) (r.pos a)) :
    (∑ i∈D,p i) + (energy (insert j ((Rack.mk y r.pos).records g)):ℝ) ≤
      (energy s:ℝ) + (j.2.2.1 : ℝ) := by
  let z := Rack.mk y r.pos
  let c : Atom V E → ℝ := fun a => (a.2.2.1 : ℝ)
  have nn (x) (hx : x ∈ g.menu Q) : 0 ≤ c x :=
    (Problem.charges hx good).1.trans (Problem.charges hx good).2.1
  have v : (energy (insert j (z.records g)):ℝ) ≤ c j + ∑ a,c (z.listed g a) := by
    rw [energy,Rat.cast_sum]
    apply (insert_cost _ c _ (nn j jn)).trans
    exact add_le_add_right (image_cost _ c (z.listed g) (fun i => nn _ (ok i).offered)) _
  have e : (∑ i∈D,p i) + (∑ a,c (z.listed g a)) ≤ (energy s:ℝ) := by
    rw [h.payout u sub,energy,h.totals (fun a => a.2.2.1),←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => (adj a).2.2.2.2.2
  change (∑ i∈D,p i) + (energy (insert j (z.records g)):ℝ) ≤ (energy s:ℝ) + c j
  linarith

variable [Enc V] [Enc E]
theorem Index.close (h : Index g s r) (good : g.Good) (nt : g.terms.Nonempty)
    (halt : g.Halt Q s) (u : Matches g r p)
    {T : Finset V} (jn : j∈g.menu Q) (en : inside j.1 T) (jt : T ⊆ g.terms)
    (span : spans (pairs V) j.1 T) (req : D ⊆ edges s)
    (sep : Disjoint (edges s \ D) j.1)
    (tree : Forest (pairs V) ((edges s \ D) ∪ j.1))
    (size : ((edges s \ D) ∪ j.1).card = (edges s).card)
    (radius : D.card ≤ Fintype.card Q) :
    ∑ i∈D,p i ≤ (j.2.2.1:ℝ) + tolerance (Structure.bill s) (g.terms.card-1) := by
  obtain ⟨en0,c0,f0⟩ := h.begin nt
  obtain ⟨y,act,comp⟩ := all_steps good (fun a => (h.attached a).ok) nt
    en0 c0 f0 en jt span (h.legal sep tree size)
  have ok : ∀ a, g.Attached (y a) (r.pos a) := comp.assigned (z:=r) h.attached act
  have near := h.near act ok jn radius
  have first := halt.closed nt near (Completed.sound comp)
  have second := h.drop good u jn req act ok
  linarith
end Rack

namespace Problem
variable {V E Q : Type} [DecidableEq Q] [DecidableEq V] [DecidableEq E]
    [Fintype Q] [Fintype V] [Enc V] [Enc E]
    {s : State V E} {g : Problem V E}

theorem closed (good : g.Good) (nt : g.terms.Nonempty) (ready : g.Feasible Q s)
    (halt : g.Halt Q s) {N} (cap : 2^(N+1) ≤ Fintype.card Q) :
    ∃ p, (Structure.bill s:ℝ) ≤ ∑ j ∈ edges s,p j ∧
      StopPrice g.graph g.terms g.price (edges s) p
        (tolerance (Structure.bill s) (edges s).card) baseRate N := by
  obtain ⟨r,h⟩ := Rack.index ready
  obtain ⟨p,u⟩ := h.opening
  refine ⟨p,h.budget u,?_⟩
  intro t pr ht nd sub many
  obtain ⟨j,offer,inside,conn,sz,charge,n⟩ := cover good _ cap t pr ht nd sub many
  refine ⟨j.1,inside,conn,sz,?_⟩
  intro D req sep f card removed
  rw [ready.2.2.1]
  exact (h.close good nt halt u offer inside sub conn req sep f card
    (removed.le.trans n)).trans (add_le_add_left charge _)
end Problem
end ST
