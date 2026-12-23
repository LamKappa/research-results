import Candidate.PrefixShelf
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}

variable {M N : Nat} {height : V → Rat} {index : Option V}
    {tails : List V} {sub : Solver V}

theorem Supports.subset (s : Supports P X k N β sub) (inc : Y ⊆ X) :
    Supports P Y k N β sub := fun h => s (fun _ m => inc (h m))

theorem slots_split (h : Division c w u v e) :
    slots X (w,r)=slots (X.filter c) (u,restrictLabels c r) +
      slots (X.filter (fun x => !c x)) (v,restrictLabels (fun x => !c x) r) :=
  slots_union (List.filter_append_perm ..) h.order

theorem full_restrict (m : w.length ≤ k) (q : Nat) :
    Restricts (throughCut height none) w w ∧ countCross (throughCut height none) w ≤ q ∧
      w.length ≤ k+q := by
  refine ⟨Restricts.identity _,?_,by omega⟩
  have h : (roads w).filter (crosses (throughCut height none))=[] :=
    List.filter_eq_nil_iff.mpr (fun _ _ => by simp [crosses,throughCut])
  rw [countCross,h];exact Nat.zero_le _

variable [DecidableEq V]

theorem level_zero (s : Safe P sub) (proof : Supports P X (k+2*q) N β sub)
    (limit : Limited P X M) (nd : X.Nodup)
    (law : Legal P (block X height index) p)
    (cap : slots (block X height index) p ≤ N) (rank : p.1.length ≤ k+q) (j : Nat) :
    Simulates P (block X height index) p (β*work P.space p.1)
      (levels P X height sub k q N M j index) := by
  have d := proof block_in (nd.filter _) law (by omega) cap
  cases j with
  | zero => rw [levels];exact d.store (s _) (limit.sub block_in) cap rank
  | succ j =>
    rw [levels]
    apply Simulates.store _ (safe_each s (levels_safe s j)) (limit.sub block_in) cap rank
    exact d.add (fun _ m => List.mem_append_left _ m)

theorem level_credit (s : Safe P sub) (proof : Supports P X (k+2*q) N β sub)
    (limit : Limited P X M) (nd : X.Nodup)
    (size : w.length ≤ k) (order : OrderedCuts height X w q tails)
    (within : ∀ v ∈ tails, v ∈ block X height index)
    (proj : Restricts (throughCut height index) w t)
    (budget : countCross (throughCut height index) w ≤ q)
    (law : Legal P (block X height index) (t,r)) (cap : slots (block X height index) (t,r) ≤ N)
    {j : Nat} (steps : tails.length ≤ j) :
    Simulates P (block X height index) (t,r) (β*remaining P.space height tails t)
      (levels P X height sub k q N M j index) := by
  induction tails generalizing t r j index with
  | nil =>
    rw [rem_zero]
    exact level_zero s proof limit nd law cap (Nat.le_trans proj.rank (Nat.add_le_add size budget)) j
  | cons x tail ih =>
    cases j with
    | zero => simp at steps
    | succ j =>
      let Y := block X height index
      let c := side height x
      obtain ⟨a,b,e,div⟩ := divide c t
      obtain ⟨less,sorted⟩ := List.pairwise_cons.mp order.1
      obtain ⟨hit,light⟩ := order.2 x (.head _)
      have here : x ∈ Y := within x (.head _)
      have nest : ∀ z ∈ tail, z ∈ block X height (some x) := by
        intro z m
        have key := order.2 z (.tail _ m)
        exact List.mem_filter.mpr ⟨key.1,decide_eq_true (Rat.le_of_lt (less z m))⟩
      have old : OrderedCuts height X w q tail := ⟨sorted,fun v m => order.2 v (.tail _ m)⟩
      have subA : Restricts (throughCut height (some x)) w a :=
        proj.trans div.first (fun _ h => nesting here h)
      have tr := slots_split (X:=Y) (r:=r) div
      have leftSize : slots (Y.filter c) (a,restrictLabels c r) ≤ N := by
        rw [tr] at cap;omega
      have rightSize : slots (Y.filter (fun u => !c u)) (b,restrictLabels (fun i => !c i) r) ≤ N := by
        rw [tr] at cap;omega
      have data := law.restrict div.first
      have alias : Y.filter c=block X height (some x) := block_first here
      rw [alias] at leftSize data
      have left := ih old nest subA light data leftSize (Nat.le_of_succ_le_succ steps)
      rw [←alias] at left
      have curr := Nat.le_trans proj.rank (Nat.add_le_add size budget)
      have both : a.length+b.length ≤ k+2*q := by
        have := Nat.le_trans (proj.fewer c) light
        rw [div.pieces];omega
      have rightSet : strip Y height x ⊆ X := fun _ m => block_in (strip_in m)
      have rightD : (strip Y height x).Nodup := (nd.filter _).filter _
      have right := proof rightSet rightD (law.restrict div.second)
        (by change b.length ≤ _;omega) rightSize
      have bothOK := simulate_combine div left right both
      have paid := div.residual less P.space
      rw [paid,Rat.mul_add,levels]
      apply Simulates.store _ (safe_each s (levels_safe s j)) (limit.sub block_in) cap curr
      exact bothOK.add (fun _ m => List.mem_append_right _
        (List.mem_flatMap.mpr ⟨x,here,m⟩))

theorem chain_credit (s : Safe P sub) (proof : Supports P X (k+2*q) N β sub)
    (limit : Limited P X M) (nd : X.Nodup)
    (law : Legal P X (w,r)) (size : w.length ≤ k) (cap : slots X (w,r) ≤ N)
    (order : OrderedCuts height X w q tails) (steps : tails.length ≤ X.length) :
    Simulates P X (w,r) (β*remaining P.space height tails w)
      (levels P X height sub k q N M X.length none) := by
  have ⟨proj,few,_⟩ := full_restrict (height:=height) size q
  have visit : ∀ v ∈ tails, v ∈ block X height none := by
    rw [block_full];exact fun v m => (order.2 v m).1
  have p := level_credit (r:=r) s proof limit nd size order visit proj few
    (by rw [block_full];exact law) (by rw [block_full];exact cap) steps
  rw [block_full] at p;exact p

end OnlineRTSP.Route
