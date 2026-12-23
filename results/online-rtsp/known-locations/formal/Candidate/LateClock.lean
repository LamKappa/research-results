import Candidate.TimedOptimal
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}


def lateEdges (o : V) (p : List (V × Rat)) (time : Rat) :=
  match suffixAt p time with
  | [] => []
  | (a,_)::l => moves a (roadList o l)

def timelyEdges (o : V) (p : List (V × Rat)) (time : Rat) :=
  let v := (prefixAt p time).map Prod.fst
  match suffixAt p time with
  | [] => moves o (v++[o])
  | (a,_)::_ => moves o (v++[a])

omit [DecidableEq V] in
theorem edge_cut (o : V) (p : List (V × Rat)) (time : Rat) :
    moves o (roadList o p)=timelyEdges o p time++lateEdges o p time := by
  unfold timelyEdges lateEdges roadList
  conv => lhs;rw [←time_cut p time,List.map_append]
  cases suffixAt p time with
  | nil => simp
  | cons q l =>
    simp only [List.map_cons,List.append_assoc,List.cons_append,moves_join,moves]
    simp

omit [DecidableEq V] in
theorem Dated.late (h : Dated d r pool o C p) {v : V × Rat} {l}
    (e : suffixAt p time=v::l) :
    time+Network.length d v.1 (roadList o l) ≤ C := by
  have ⟨q,z⟩ := h.tail _ e
  have m := time_budget z
  rw [List.map_append] at m
  exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.le_of_lt q)) m

omit [DecidableEq V] in
theorem Dated.available (h : Dated d r pool o C p) (p0 : 0 ≤ time)
    (u : ∃ x ∈ pool, time < r x) : time+sumOn (lateEdges o p time) (fare d) ≤ C := by
  obtain ⟨x,m,v⟩ := u
  cases e : suffixAt p time with
  | nil =>
    have z := h.unseen p0 m v
    rw [e] at z;contradiction
  | cons q l => rw [lateEdges,e];exact h.late e

theorem Geometry.reads (h : Geometry d pool o se s t K)
    (full : ∀ v, v ∈ pool) (walk : Dated d r pool o C p)
    (pos : 0 ≤ time) (_hit : a ∈ labelList se t)
    (open0 : ∃ v ∈ pool, time < r v) {U : List V} (nd : U.Nodup)
    (root : center d se t o a ∈ U)
    (pending : ∀ v ∈ U, v=center d se t o a ∨ v ∈ cell d pool se t a ∧ time < r v) :
    Price.mu pool U d ≤ areaI d se t (lateEdges o p time) a+
      (allowance d pool se s t o (moves o (roadList o p)) a+2*Geo.diameter d (cell d pool se t a)) := by
  have eq := edge_cut o p time
  have sub : (lateEdges o p time).Sublist (moves o (roadList o p)) := by
    rw [eq];exact List.sublist_append_right ..
  have nonempty : suffixAt p time≠[] := by
    obtain ⟨v,m,t⟩ := open0
    have z := walk.unseen pos m t
    intro e;rw [e] at z;contradiction
  cases l : suffixAt p time with
  | nil => contradiction
  | cons v u =>
    have right : endpoint v.1 (roadList o u)=o := Route.via_endpoint ..
    have late : lateEdges o p time=moves v.1 (roadList o u) := by rw [lateEdges,l]
    rw [late] at sub ⊢
    refine h.individual full right sub ⟨nd,root,?_⟩
    intro y z
    rcases pending y z with a'|⟨m,k⟩
    · exact .inl a'
    have q := walk.unseen pos (full y) k
    rw [l,List.map_cons] at q
    exact .inr ⟨m,List.mem_append_left [o] q⟩

theorem no_start {g : Graph V} (zero : ∀ e ∈ g, house d se t e.1≠some a) :
    areaI d se t g a=0 := by
  unfold areaI
  rw [←all_zero g];apply sumOn_congr
  intro e m;rw [internalBill,billAt,ite_eq_right (zero e m)]

omit [DecidableEq V] in
theorem origin (x : V) (l : List V) (z : V) (e : Edge V)
    (m : e ∈ moves x (l++[z])) : e.1 ∈ x::l := by
  induction l generalizing x with
  | nil => have g : e=(x,z) := List.mem_singleton.mp m;rw [g];exact .head _
  | cons a l ih =>
    rw [List.cons_append,moves] at m
    rcases List.mem_cons.mp m with rfl|p
    · exact .head _
    · exact .tail _ (ih a p)

theorem no_visit (p : List (V × Rat)) (time : Rat) (o : V)
    (missing : ∀ v ∈ o::(prefixAt p time).map Prod.fst, house d se t v≠some a) :
    areaI d se t (moves o (roadList o p)) a=areaI d se t (lateEdges o p time) a := by
  have z : areaI d se t (timelyEdges o p time) a=0 := by
    apply no_start
    intro e k
    apply missing
    unfold timelyEdges at k
    split at k <;> exact origin _ _ _ e k
  rw [edge_cut,areaI,sum_append]
  change areaI d se t (timelyEdges o p time) a+_=_
  rw [z,Rat.zero_add];rfl

end OnlineRTSP.Geo
