import Candidate.Offline2087.Rank
import Candidate.PairTime

/-! §2.1. Keep the physical connector and add a subset of its edges.
This implements one or two copies per link without finding parity shores
one by one. Duplicated or unused port labels do not create free rides. -/
namespace Offline2087.Ports
open OnlineRTSP OnlineRTSP.Network
variable {V : Type}

def request (tree : Graph V) (target : List V) : Join.Instance V (Edge V) :=
  ⟨id,incidence tree++target⟩

theorem cross_for_repair {tree : Graph V} {target : List V} {r : V}
    (span : Covers target [r] tree) (even : Cut.EvenSet target)
    {S : V → Bool} (need : Join.rhs (request tree target) S=true) :
    ∃ e ∈ tree, Payment.crosses S e=true := by
  apply Classical.byContradiction;intro fail
  have off (e) (k : e ∈ tree) : Payment.crosses S e=false := by
    by_cases m : Payment.crosses S e=true
    · exact False.elim (fail ⟨e,k,m⟩)
    · grind
  have constant : ConstantOn S tree := by intro e h;have t := off e h;unfold Payment.crosses at t;grind
  have h : flips S tree=false := Join.toggle_all_false off
  change Join.toggle (incidence tree++target) S=true at need
  rw [Join.toggle_join,parity_of_incidence,h] at need
  have eq : Join.toggle target S=true := by simpa using need
  obtain ⟨⟨x,m,a⟩,⟨y,n,b⟩⟩ := Cut.odd_splits even eq
  cases u : S r with
  | true =>
    have := span S (by intro v k;obtain rfl := List.mem_singleton.mp k;exact u) constant y n
    grind
  | false =>
    have := span (fun v => !(S v)) (by intro v k;obtain rfl := List.mem_singleton.mp k;rw [u];rfl)
      (fun e k => by dsimp only;rw [constant e k]) x m
    rw [a] at this;contradiction

theorem feasible {tree : Graph V} {target : List V} {r : V}
    (span : Covers target [r] tree) (even : Cut.EvenSet target) :
    Join.Feasible (request tree target) tree (fun _ => 1) := by
  refine ⟨fun _ _ => by grind,fun S k => ?_⟩
  obtain ⟨e,h,t⟩ := cross_for_repair span even k
  let f := Join.chooseOn (Join.cross (request tree target) S) (fun _ => (1:Rat))
  have pos : ∀ a ∈ tree, 0 ≤ f a := by intro a _;unfold f Join.chooseOn;split <;> grind
  have u := Payment.member_le pos h
  rwa [show f e=1 from ite_eq_left t] at u

variable [DecidableEq V]

def spare (vs : List V) (tree : Graph V) (target : List V) :=
  Join.cheapestJoin (Flow.detect vs) (request tree target) tree (fun _ => 0)
def pad (vs : List V) (tree : Graph V) (target : List V) := tree++spare vs tree target

theorem valid {vs : List V} {tree : Graph V} {target : List V} {r : V}
    (full : ∀ v, v ∈ vs) (nd : vs.Nodup) (clean : tree.Nodup)
    (span : Covers target [r] tree) (even : Cut.EvenSet target) (d : Space V) :
    (∀ S, flips S (pad vs tree target)=Join.toggle target S) ∧
    sumOn (pad vs tree target) (fare d) ≤ 2*sumOn tree (fare d) ∧
    (∀ e, e ∈ pad vs tree target ↔ e ∈ tree) := by
  obtain ⟨f,h,_⟩ := Join.joins_below (w:=fun _ => 0) full nd clean (feasible span even)
    (fun _ _ => Rat.le_refl)
  have ok : Join.Least (request tree target) tree (fun _ => 0) (spare vs tree target) :=
    Join.get_cheapest full nd (Flow.detects full nd) clean (clean.filter f)
      (fun _ m => (List.mem_filter.mp m).1) (Join.recover_list h)
  refine ⟨?_,?_,?_⟩
  · intro S
    have q : flips S (spare vs tree target)=Join.toggle (incidence tree++target) S := ok.valid S
    rw [Join.toggle_join,parity_of_incidence] at q
    have s : flips S (pad vs tree target) = (flips S tree ^^ flips S (spare vs tree target)) :=
      Join.toggle_join .. 
    rw [s,q];simp
  · have a := Quota.sum_subset (w:=fare d) ok.simple ok.original (fun _ _ => d.pos ..)
    rw [pad,sum_append];grind
  · intro e
    rw [pad,List.mem_append]
    exact ⟨fun x => x.elim id (fun m => ok.original m),fun m => .inl m⟩

section
open OnlineRTSP.Bit OnlineRTSP.Stack
variable {I : Type} {n : I → Nat} {s : I → Expr} {A : I → Type}
    [∀ i, Codec (A i)] [∀ i, DecidableEq (A i)] [∀ i, Faithful (A i)]
    {vs target : ∀ i, List (A i)} {tree : ∀ i, Graph (A i)}

theorem program (p : Pool n s vs) (h : Calc n s tree) (t : Calc n s target) :
    Calc n s (fun i => pad (vs i) (tree i) (target i)) := by
  have z : Atlas n s vs (fun i => Network.complete (vs i))
      (fun i => request (tree i) (target i)) (fun _ _ => 0) :=
    ⟨p,p.graph,fun ⦃_ _⦄ _ _ _ w => w,(h.code.const (0:Nat)).calc.constant⟩
  exact h.append (z.cheapest (h.incidence.append t) h)
end
end Offline2087.Ports
