import RP.SF167.Node
import RP.SF167.Finish
/-!
A single fixed deterministic menu at each purchased support. Quotients keep the
original IDs and all demands. The recursion never reads the comparison budgets.
An occurrence (not a support) is the unit of accounting in the lower bound.
-/
namespace R67
open Finset
noncomputable section

structure Menu (E : Type) where
  stop : Finset E
  count : ℕ
  purchase : Fin count → Finset E
  mass : Fin count → ℚ
  nn : ∀ i, 0 ≤ mass i

structure Program (E : Type) where
  leaf : Finset E → Finset E
  book : Finset E → Menu E

namespace Program
variable {V E D : Type} [DecidableEq E] (a : Program E) (g : Net V E D)

def Index (P : Finset E) := Fin (a.book P).count
instance (P : Finset E) : Fintype (a.Index P) := by unfold Index; infer_instance
abbrev pay (P : Finset E) (i : a.Index P) := (a.book P).purchase i
abbrev nextSet (P : Finset E) (i : a.Index P) := P ∪ a.pay P i

def run : ℕ → Finset E → Finset E
  | 0, P => a.leaf P
  | n+1, P =>
    g.cheapestOf (a.book P).stop
      (List.ofFn (fun i : Fin (a.book P).count => a.pay P i ∪ run n (a.nextSet P i)))

def wellFormed : Prop :=
  (∀ P, g.completes P (a.leaf P)) ∧ (∀ P, g.completes P (a.book P).stop)

theorem completes (h : a.wellFormed g) (n : ℕ) (P : Finset E) :
    g.completes P (a.run g n P) := by
  induction n generalizing P with
  | zero => exact h.1 P
  | succ n ih =>
    rw [run]
    let xs := List.ofFn (fun i : Fin (a.book P).count => a.pay P i ∪ a.run g n (a.nextSet P i))
    have hm := (g.cheapestOf_spec (a.book P).stop xs).1
    rcases List.mem_cons.mp hm with he|he
    · rw [he]; exact h.2 P
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp he
      rw [← hi]
      exact g.completes_add (ih (a.nextSet P i))

theorem le_stop (n : ℕ) (P : Finset E) :
    g.bill (a.run g (n+1) P) ≤ g.bill (a.book P).stop := by
  rw [run]
  exact (g.cheapestOf_spec _ _).2 _ (List.mem_cons_self)

theorem le_child (n : ℕ) (P : Finset E) (i : a.Index P) :
    g.bill (a.run g (n+1) P) ≤ g.bill (a.pay P i) + g.bill (a.run g n (a.nextSet P i)) := by
  rw [run]
  apply le_trans _ (g.union_le _ _)
  apply (g.cheapestOf_spec _ _).2
  exact List.mem_cons.mpr (.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))

def outcomes (P : Finset E) (t : a.Index P → ℚ) : Outcomes (a.Index P) where
  mass := (a.book P).mass
  buy i := g.bill (a.pay P i)
  rem := t
  nn := (a.book P).nn

/-- Projection of local linear conditions down to a scalar tree.
The variable T may be any lower-budget certificate, not just a true optimum. -/
def admits : ℕ → (P : Finset E) → ℚ → Prop
  | 0, P, T => 0 ≤ T ∧ g.bill (a.leaf P) ≤ 2*T
  | n+1, P, T =>
    0 ≤ T ∧ ∃ t : a.Index P → ℚ,
      (a.outcomes g P t).total ≤ B₀ ∧
      g.bill (a.book P).stop + p * (a.outcomes g P t).drift T ≤ (r-δ)*T ∧
      ∀ i, t i ≤ T ∧ admits n (a.nextSet P i) (t i)

theorem cost {n : ℕ} {P : Finset E} {T : ℚ} (h : a.admits g n P T) :
    g.bill (a.run g n P) ≤ (r + overhang n)*T := by
  induction n generalizing P T with
  | zero =>
    rw [overhang_zero,run]
    exact h.2
  | succ n ih =>
    rw [admits] at h
    obtain ⟨ht,t,hb,hd,hc⟩ := h
    rw [overhang_succ]
    apply (a.outcomes g P t).step ht (overhang_nn n) hb hd
      (fun i => (hc i).1) (a.le_stop g n P)
    intro i
    exact (a.le_child g n P i).trans (add_le_add_right (ih (hc i).2) _)

theorem cost_at_depth {P : Finset E} {T : ℚ} (h : a.admits g depth P T) :
    g.bill (a.run g depth P) ≤ (33567/20000)*T := by
  have k0 := a.cost g h
  rw [overhang_end,add_zero] at k0
  exact k0


variable [Fintype E]

def solvesWith (es : List E) := g.finish es (a.run g depth g.free)

theorem same_output (es : List E) (hall : ∀ e, e ∈ es)
    (hg : g.possible) (h : a.wellFormed g)
    {T : ℚ} (hT : a.admits g depth g.free T) :
    ∃ H, a.solvesWith g es = some H ∧ g.serves H ∧ g.forest H ∧
      g.opt ∅ ≤ g.bill H ∧ g.bill H ≤ (33567/20000)*T := by
  have hc := a.completes g h depth g.free
  obtain ⟨hs,hf,hp⟩ := g.prune_all es _ hc (fun i _ => hall i)
  unfold solvesWith Net.finish
  rw [ite_eq_left hg]
  refine ⟨_,rfl,hs,hf,g.opt_le ?_,?_⟩
  · simpa [Net.completes] using hs
  · exact hp.trans ((g.union_le _ _).trans (by rw [g.free_zero,zero_add]; exact a.cost_at_depth g hT))

end Program
end
end R67
