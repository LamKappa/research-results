import Candidate.RealOutlay
namespace OnlineRTSP.Excursion
open Network
variable {V : Type} [DecidableEq V] {pool vs marks need later kept rest : List V}
    {d : Space V} {o x y : V} {g h k : Graph V} {a b : Trip V}

variable {fixed nodes : List V}

variable {roads : List V × List V} {pending : V → Bool} {B E : Rat}


def room (vs need fixed : List V) :=
  vs.filter (fun x => decide (x ∈ need) || decide (x ∈ fixed))

def demand (need fixed : List V) (pending : V → Bool) := need.filter pending++fixed

theorem Prepared.site (p : Prepared vs need fixed marks o) :
    x ∈ room vs need fixed ↔ x ∈ need ∨ x ∈ fixed := by
  simp only [room,List.mem_filter,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨And.right,fun q => ⟨q.elim (fun z => p.has z) (fun z => p.contacts z),q⟩⟩

theorem Prepared.requirements (p : Prepared vs need fixed marks o) (pending : V → Bool) :
    Branch.Request (room vs need fixed) (marks++fixed) fixed (demand need fixed pending) o := by
  refine ⟨?_,fun _ m => List.mem_append_right _ m,fun _ m => List.mem_append_right _ m,?_,p.root⟩
  · intro x m;rw [p.site]
    exact (List.mem_append.mp m).imp (fun h => p.chosen h) id
  · intro x m;rw [p.site]
    exact (List.mem_append.mp m).imp (fun h => (List.mem_filter.mp h).1) id

def acquire (d : Space V) (vs need fixed marks : List V) (o : V) (pending : V → Bool) :=
  Branch.both (room vs need fixed) (marks++fixed) fixed (demand need fixed pending) o (fare d)

def sortie (d : Space V) (pool vs need fixed marks : List V) (o : V) (pending : V → Bool) :=
  insert d pool vs need fixed marks o pending (acquire d vs need fixed marks o pending)

def test (vs need fixed marks : List V) (pending : V → Bool) :=
  Branch.Reference (room vs need fixed) (marks++fixed) fixed (demand need fixed pending)

theorem acquisition (d : Space V) (ready : Prepared vs need fixed marks o)
    (pending : V → Bool) :
    let g := acquire d vs need fixed marks o pending
    Local vs g ∧ Covers (need.filter pending) fixed g ∧ Covers need (marks++fixed) g ∧
    ∀ F, test vs need fixed marks pending F → sumOn g (fare d) ≤ sumOn (Branch.carried F) (fare d) := by
  have nn : Branch.Nonnegative (room vs need fixed) (fare d) := fun _ _ => d.pos ..
  have ⟨sol,cheap⟩ := Branch.two_levels (ready.distinct.filter _) (ready.requirements pending) nn
  obtain ⟨ordinary,high⟩ := sol.components
  refine ⟨?_,?_,?_,cheap⟩
  · intro e m
    obtain ⟨a,b⟩ := sol.inside e m
    exact ⟨(List.mem_filter.mp a).1,(List.mem_filter.mp b).1⟩
  · exact fun c q e _ m => high c q e _ (List.mem_append_left _ m)
  · exact fun c q e _ m => ordinary c q e _ (ready.site.mpr (.inl m))

theorem actual_sortie (d : Space V) (pending : V → Bool) (full : ∀ x, x ∈ pool)
    (unique : pool.Nodup) (ready : Prepared vs need fixed marks o)
    (cover : via d o o marks ≤ B+E) (nn : 0 ≤ E) :
    let r := sortie d pool vs need fixed marks o pending
    validMove need marks pending r ∧ ∀ F, test vs need fixed marks pending F →
      outlay d o B r ≤ sumOn (Branch.carried F) (fare d)+Price.mu pool vs d/2+
        2*Geo.treeCost d fixed o+E := by
  obtain ⟨loc,late,t,p⟩ := acquisition d ready pending
  obtain ⟨law,cost⟩ := charge_one d full unique ready loc late t cover nn
  refine ⟨law,fun F m => Rat.le_trans cost ?_⟩
  have := p F m;grind

end OnlineRTSP.Excursion
