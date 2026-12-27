import Candidate.Offline2087.ColorValid
import Candidate.Offline2087.Dormant

/-! Integer comparison graphs supply the same polytope. Retaining at
most two units per directed copy only concerns the LP witness. An odd
number of original copies is never replaced by an even number in a tour. -/
namespace Offline2087.Color
open OnlineRTSP OnlineRTSP.Network Payment
variable {V C : Type} [DecidableEq V]

def count (g : Graph V) (e : Edge V) := sumOn g (fun u => if u=e then 1 else 0)
def cap (g : Graph V) (e : Edge V) := min 2 (count g e)

theorem count_nn (g : Graph V) (e : Edge V) : 0 ≤ count g e := by
  apply nn_sum;intro u _;split <;> decide

theorem cap_ok (g : Graph V) (e : Edge V) : 0 ≤ cap g e ∧ cap g e ≤ 2 := by
  have := count_nn g e
  unfold cap;grind

theorem recount {vs : List V} (all : ∀ v, v ∈ vs) (nd : vs.Nodup) (g : Graph V)
    (f : Edge V → Rat) :
    pay (Network.complete vs) (count g) f = sumOn g f := by
  unfold pay count
  simp only [←sum_scale]
  rw [commute (Network.complete vs) g (fun e u => (if u=e then 1 else 0)*f e)]
  apply sumOn_congr;intro u _
  apply Eq.trans _ (sum_one (simple_edges nd) (Stored.all_edges vs all u) f)
  apply sumOn_congr;intro e _;split <;> grind

theorem cap_cost {vs : List V} (all : ∀ v, v ∈ vs) (nd : vs.Nodup) (g : Graph V)
    (f : Edge V → Rat) (n : ∀ e, 0 ≤ f e) :
    pay (Network.complete vs) (cap g) f ≤ sumOn g f := by
  rw [←recount all nd g f]
  apply sumOn_mono;intro e _
  exact Rat.mul_le_mul_of_nonneg_right (by unfold cap;grind) (n _)

theorem cap_cross {vs : List V} (all : ∀ v, v ∈ vs) (nd : vs.Nodup) (g : Graph V)
    (S : V → Bool) (a : 2 ≤ Quota.degree g S) :
    2 ≤ boundary (Network.complete vs) (cap g) S := by
  by_cases h : ∃ e, crosses S e=true ∧ 2 ≤ count g e
  · obtain ⟨e,p,k⟩ := h
    have n (v) (_ : v ∈ Network.complete vs) : 0 ≤ edgeCut S v (cap g v) := by
      unfold edgeCut;split
      · exact Rat.le_refl
      · exact (cap_ok ..).1
    have x := member_le n (Stored.all_edges vs all e)
    have t : edgeCut S e (cap g e)=2 := by
      unfold crosses at p;unfold edgeCut cap;grind
    rw [t] at x;exact x
  · let f := fun e => if crosses S e then (1:Rat) else 0
    have p : boundary (Network.complete vs) (cap g) S =
        pay (Network.complete vs) (count g) f := by
      apply sumOn_congr;intro e _
      have n := fun u k => h ⟨e,u,k⟩
      unfold edgeCut f cap crosses
      unfold crosses at n;grind
    rw [p,recount all nd]
    exact a

/- Rootless oddness is computed on the original multigraph, before capping. -/
omit [DecidableEq V] in
theorem even_hit {g : Graph V} {S : V → Bool}
    (q : flips S g=false) (m : ∃ e ∈ g, crosses S e=true) : 2 ≤ Quota.degree g S := by
  obtain ⟨e,h,t⟩ := m
  have one : 1 ≤ Quota.degree g S := by
    have p := member_le (l:=g) (fun u _ => Quota.bit_nn (crosses S u)) h
    rw [t] at p;exact p
  apply Quota.degree_two one
  intro k
  have l := Quota.degree_integral g S
  rw [k] at l
  have p : (g.filter (crosses S)).length=1 :=
    Rat.natCast_inj.mp (by rw [Rat.natCast_ofNat];exact l.symm)
  obtain ⟨x,z⟩ := List.length_eq_one_iff.mp p
  have a := Join.toggle_filter g (crosses S) (fun _ => true)
  rw [z] at a
  simp only [Bool.and_true] at a
  change true = flips S g at a
  rw [q] at a;contradiction

namespace System
variable {s : System C V}
structure Comparison (s : System C V) (graph : C → Graph V) (assign : V → C) : Prop where
  possible : ∀ v, v ∉ s.ports → s.eligible (assign v) v=true
  service : ∀ v, v ∉ s.ports → Covers [v] s.ports (graph (assign v))
  odd : ∀ i (S : V → Bool), (∀ p ∈ s.ports, S p=false) → flips S (graph i)=false
  price : ∀ i, sumOn (graph i) s.cost ≤ s.budget i

variable [DecidableEq C]
def witness (s : System C V) (graph : C → Graph V) (assign : V → C) : Fraction C V where
  Y i v := if v ∈ s.ports then 0 else if assign v=i then 1 else 0
  X i := cap (graph i)

variable {graph : C → Graph V} {assign : V → C}
theorem from_comparison (d : s.Data) (nn : ∀ e, 0 ≤ s.cost e)
    (p : s.Comparison graph assign) : s.Valid (s.witness graph assign) := by
  refine ⟨?_,?_,fun i e => cap_ok ..,fun i => Rat.le_trans
    (cap_cost d.vs_full d.vs_clean (graph i) s.cost nn) (p.price i),?_⟩
  · intro i v
    by_cases m : v ∈ s.ports
    · simp only [witness,ite_eq_left m,bound];grind
    · have l := p.possible v m
      simp only [witness,ite_eq_right m,bound]
      by_cases h : assign v=i
      · rw [←h,l];grind
      · grind
  · intro v
    by_cases m : v ∈ s.ports
    · simp only [witness,want,ite_eq_left m,all_zero]
    · simp only [witness,want,ite_eq_right m]
      exact sum_one d.labels_clean (d.labels_full (assign v)) (fun _ => 1)
  · intro i S away v hit
    have m : v ∉ s.ports := fun t => by have := away _ t;grind
    simp only [witness,ite_eq_right m]
    by_cases k : assign v=i
    · subst i
      have used : ∃ e ∈ graph (assign v), crosses S e=true := by
        apply Classical.byContradiction;intro h
        have u : ConstantOn (fun x => !(S x)) (graph (assign v)) := by
          intro e q
          have w := fun l => h ⟨e,q,l⟩
          unfold crosses at w;dsimp only;grind
        have t := p.service v m _ (fun x t => by simp [away x t]) u v (.head _)
        rw [hit] at t;contradiction
      rw [ite_eq_left rfl,Rat.mul_one]
      exact cap_cross d.vs_full d.vs_clean _ S (even_hit (p.odd _ _ away) used)
    · rw [ite_eq_right k,Rat.mul_zero]
      apply nn_sum;intro e _
      unfold edgeCut;split
      · exact Rat.le_refl
      · exact (cap_ok ..).1

theorem exists_flow (d : s.Data) (nn : ∀ e, 0 ≤ s.cost e)
    (p : s.Comparison graph assign) : ∃ q, s.solve=some q ∧ s.Valid q := by
  have a := solve_spec d
  cases k : s.solve with
  | none =>
    rw [k] at a
    exact False.elim (a ⟨_,from_comparison d nn p⟩)
  | some q =>
    rw [k] at a;exact ⟨q,rfl,a⟩
end System
end Offline2087.Color
