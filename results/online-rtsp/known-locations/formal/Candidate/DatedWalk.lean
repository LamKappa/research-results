import Candidate.PhysicalPair
namespace OnlineRTSP.Geo
open Network

variable {V : Type}

def Follows (d : Space V) (r : V → Rat) : List (V × Rat) → Prop
  | [] | [_] => True
  | a::b::l => a.2 + d.d a.1 b.1 ≤ b.2 ∧ r b.1 ≤ b.2 ∧ Follows d r (b::l)

variable {r : V → Rat} {d : Space V} {p : List (V × Rat)} {x y o : V} {t T : Rat}

theorem next_later (h : Follows d r ((x,t)::p)) : ∀ v ∈ p, t ≤ v.2 ∧ r v.1 ≤ v.2 := by
  induction p generalizing x t with
  | nil => simp
  | cons v p ih =>
    obtain ⟨a,b,q⟩ := h
    have z : t ≤ v.2 := by have := d.pos x v.1;dsimp only at a;grind
    intro y m
    rcases List.mem_cons.mp m with rfl|u
    · exact ⟨z,b⟩
    · have w := ih (x:=v.1) (t:=v.2) q _ u
      exact ⟨Rat.le_trans z w.1,w.2⟩

theorem time_budget (h : Follows d r ((x,t)::(p++[(o,T)]))) :
    t+length d x ((p++[(o,T)]).map Prod.fst) ≤ T := by
  induction p generalizing x t with
  | nil =>
    have g := h.1
    change t+(d.d x o+0) ≤ T
    dsimp only at g;grind
  | cons v p ih =>
    obtain ⟨a,_,b⟩ := h
    have m := ih (x:=v.1) (t:=v.2) b
    rw [List.cons_append,List.map_cons,next_length];dsimp only at a;grind

structure Dated (d : Space V) (r : V → Rat) (pool : List V) (o : V) (T : Rat)
    (p : List (V × Rat)) : Prop where
  chronology : Follows d r ((o,0)::(p++[(o,T)]))
  depot : r o=0
  complete : (o::p.map Prod.fst).Perm pool

def prefixAt (p : List (V × Rat)) (t : Rat) := p.takeWhile (fun z => decide (z.2 ≤ t))
def suffixAt (p : List (V × Rat)) (t : Rat) := p.dropWhile (fun z => decide (z.2 ≤ t))

theorem time_cut (p : List (V × Rat)) (t : Rat) : prefixAt p t++suffixAt p t=p :=
  List.takeWhile_append_dropWhile

variable {pool : List V} {y0 : Rat} {l : List (V × Rat)}
theorem Dated.tail (h : Dated d r pool o T p) (t : Rat)
    (z : suffixAt p t= (x,y0)::l) :
    t<y0 ∧ Follows d r ((x,y0)::(l++[(o,T)])) := by
  have chain := h.chronology
  clear h
  suffices a : ∀ v, Follows d r (v::(p++[(o,T)])) →
      t<y0 ∧ Follows d r ((x,y0)::(l++[(o,T)])) from a _ chain
  clear chain
  induction p with
  | nil => contradiction
  | cons b p ih =>
    intro v f
    rw [suffixAt,List.dropWhile] at z
    split at z
    · exact ih z b f.2.2
    · rename_i notEarly
      have q : t<b.2 := by grind
      obtain ⟨rfl,rfl⟩ := List.cons.inj z
      exact ⟨q,f.2.2⟩

theorem Dated.prefix (h : Dated d r pool o T p) {v : V × Rat}
    (q : v ∈ prefixAt p t) : r v.1 ≤ t := by
  have a : v ∈ p := by rw [←time_cut p t];exact List.mem_append_left _ q
  have u := (next_later h.chronology v (List.mem_append_left _ a)).2
  have bound : v.2 ≤ t := by
    clear h a u
    induction p with
    | nil => contradiction
    | cons a p ih =>
      rw [prefixAt,List.takeWhile] at q;split at q
      · rename_i k
        rcases List.mem_cons.mp q with rfl|m
        · exact of_decide_eq_true k
        · exact ih m
      · contradiction
  exact Rat.le_trans u bound

theorem Dated.unseen (h : Dated d r pool o T p) (pos : 0 ≤ t) (m : x ∈ pool) (later : t<r x) :
    x ∈ (suffixAt p t).map Prod.fst := by
  have hit := h.complete.symm.subset m
  rcases List.mem_cons.mp hit with rfl|v
  · have := h.depot;grind
  · rw [←time_cut p t,List.map_append] at v
    rcases List.mem_append.mp v with e|e
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
      have := h.prefix hj;grind
    · exact e

def roadList (o : V) (p : List (V × Rat)) := p.map Prod.fst++[o]

theorem Dated.trip (h : Dated d r pool o T p) : completeWalk pool o (roadList o p) := by
  refine ⟨fun _ m => List.mem_append_left [o] (h.complete.symm.subset m),?_,Route.via_endpoint ..⟩
  intro z m
  have e : z ∈ (o::p.map Prod.fst)++[o] := m
  rcases List.mem_append.mp e with q|q
  · exact h.complete.subset q
  · exact h.complete.subset (List.mem_cons.mpr (.inl (List.mem_singleton.mp q)))

theorem Dated.length (h : Dated d r pool o T p) : Network.length d o (roadList o p) ≤ T := by
  have a := time_budget h.chronology
  rw [Rat.zero_add,List.map_append] at a
  exact a

end OnlineRTSP.Geo
