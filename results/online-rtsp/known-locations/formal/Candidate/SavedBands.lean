import Candidate.Radiating
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}

variable {height : V → Rat} {x : V} {tail : List V}

def residual (d : Space V) (height : V → Rat) (tail : List V) (a : Arc V) :=
  if taken height tail a then 0 else distance d a

theorem Division.residual (split : Division (side height x) w u v e)
    (ordered : ∀ y ∈ tail, height y < height x) (d : Space V) :
    remaining d height (x::tail) w=remaining d height tail u+work d v := by
  let F := Route.residual d height (x::tail)
  have a : sumOn e F=0 := by
    rw [←all_zero e];apply sumOn_congr
    intro i m
    have q : taken height (x::tail) i=true := List.any_eq_true.mpr ⟨_,.head _,split.mixed _ m⟩
    exact ite_eq_left q
  have b : sumOn (roads u) F=remaining d height tail u := by
    apply sumOn_congr
    intro i m
    obtain ⟨y,z⟩ := split.left.arc m
    simp [F,Route.residual,taken,crosses,y,z]
  have t : sumOn (roads v) F=work d v := by
    apply sumOn_congr;intro i m
    have off : taken height (x::tail) i ≠ true := by
      intro h
      obtain ⟨y,p,eq⟩ := List.any_eq_true.mp h
      obtain ⟨l,r⟩ := split.right.arc m
      have le : height y ≤ height x := by
        rcases List.mem_cons.mp p with rfl|p
        · exact Rat.le_refl
        · exact Rat.le_of_lt (ordered _ p)
      have b₁ := of_decide_eq_false l;have b₂ := of_decide_eq_false r
      have t₁ : ¬height i.2.1 ≤ height y := by grind
      have t₂ : ¬height i.2.2 ≤ height y := by grind
      rw [crosses,side,side,decide_eq_false t₁,decide_eq_false t₂] at eq
      contradiction
    exact ite_eq_right off
  change sumOn (roads w) F=_
  rw [sum_perm split.order.edges,sum_append,sum_append,a,b,t,Rat.zero_add]

theorem rem_zero (d : Space V) (r : V → Rat) (w : Series V) : remaining d r [] w=work d w := by
  apply sumOn_congr;intro _ _;rfl

theorem residual_nn (d : Space V) (r : V → Rat) (t : List V) (w : Series V) :
    0 ≤ remaining d r t w := by
  apply nn_sum;intro a _
  split
  · exact Rat.le_refl
  · exact nonneg ..

theorem saved_nn (d : Space V) (r : V → Rat) (t : List V) (w : Series V) :
    0 ≤ saved d r t w := by
  apply nn_sum;intro a _
  split
  · exact nonneg ..
  · exact Rat.le_refl

def OrderedCuts (height : V → Rat) (X : List V) (w : Series V) (q : Nat) (t : List V) :=
  t.Pairwise (fun a b => height b < height a) ∧
    ∀ v ∈ t, v ∈ X ∧ countCross (side height v) w ≤ q

theorem Levels.chain {m : List (Band V)} {R : Rat}
    (data : Levels height X R m) (w : Series V) (q : Nat) :
    OrderedCuts height X w q (cuts height w q m) := by
  constructor
  · rw [cuts,List.pairwise_map]
    exact data.sorted.sublist List.filter_sublist
  · intro v h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    have u := List.mem_filter.mp m
    exact ⟨(data.sites _ u.1).1,of_decide_eq_true u.2⟩

theorem cut_size {y : V} {R : Rat} {m : List (Band V)}
    (sorted : Levels height X R m) (z : y ∈ m.map Prod.fst)
    (far : ∃ p ∈ X, height p=R) :
    0<(X.filter (side height y)).length ∧
    0<(X.filter (fun i => !side height y i)).length := by
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp z
  have b := sorted.sites a t
  obtain ⟨p,q,e⟩ := far
  constructor
  · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨b.1,decide_eq_true Rat.le_refl⟩)
  · have k : ¬height p ≤ height a.1 := by have := b.2.1;grind
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨q,by rw [side,decide_eq_false k];rfl⟩)

end OnlineRTSP.Route
