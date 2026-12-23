import Candidate.TwoPathMachine
namespace OnlineRTSP.Network
open Join

variable {V : Type} [DecidableEq V] {g k : Graph V} {x y : V}

theorem odd_supplement (par : ∀ c, ConstantOn c k → flips c g=(c x ^^ c y)) :
    ∃ copies, copies.Sublist k ∧ parity (g++k++copies) x y := by
  have choice := payPatch ((x,y)::(g++k)) k (by
    intro c h
    rw [flips_at,flips_add,par c h,flips_flat h]
    exact (show ∀ a b : Bool, ((a ^^ b) ^^ ((a ^^ b) ^^ false))=false by decide) _ _)
  obtain ⟨c,m,ok⟩ := choice
  refine ⟨c,m,?_⟩
  intro i
  have r := ok (point i)
  rw [List.cons_append,flips_at,odd_at] at r
  have e : odd i (g++k++c)=(point i x ^^ point i y) := by
    exact (show ∀ a b : Bool, (a ^^ b)=false → b=a by decide)
      (point i x ^^ point i y) (odd i (g++k++c)) r
  rw [e,point,point,endsOdd]
  grind

theorem pay_open (d : Space V) {targets : List V}
    (conn : Covers targets [x] (g++k)) (par : ∀ c, ConstantOn c k → flips c g=(c x ^^ c y)) :
    ∃ path, endpoint x path=y ∧ targets ⊆ x::path ∧
      length d x path ≤ sumOn g (fare d)+2*sumOn k (fare d) := by
  obtain ⟨copies,small,q⟩ := odd_supplement par
  have z := runs_trace q (Nat.le_refl _)
  let a := trace (g++k++copies).length x (g++k++copies)
  let hit := fun i => decide (i ∈ x::a.way)
  have roots : ∀ i ∈ [x],hit i=true := by simp [hit]
  have same : ConstantOn hit (g++k++copies) := by
    intro p m
    rcases z.support p m with left|⟨u,v⟩
    · have u : p.1 ∉ x::a.way := fun w => z.spent _ w p left (.inl rfl)
      have v : p.2 ∉ x::a.way := fun w => z.spent _ w p left (.inr rfl)
      exact (decide_eq_false u).trans (decide_eq_false v).symm
    · exact (decide_eq_true u).trans (decide_eq_true v).symm
  have ok := conn hit roots ((constant_join ..).mp same).1
  refine ⟨a.way,z.finish,fun i m => of_decide_eq_true (ok i m),?_⟩
  have cost := z.payment (fare d) d.symm
  rw [sum_append,sum_append] at cost
  change _=length d x a.way+sumOn a.left (fare d) at cost
  have := nn_sum (l:=a.left) (f:=fare d) (fun _ _ => d.pos ..)
  have := sub_cost (fare d) (fun _ => d.pos ..) small
  grind

end OnlineRTSP.Network
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}


theorem Geometry.open_piece (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (last : endpoint x l=y) {X : List V}
    (_left : project d se t o x ∈ X) (right : project d se t o y ∈ X) :
    ∃ path, endpoint (project d se t o x) path=project d se t o y ∧ path ⊆ X ∧
      (∀ v ∈ x::l, project d se t o v ∈ X → project d se t o v ∈ project d se t o x::path) ∧
      length d (project d se t o x) path ≤
        externalUse d se s t o (moves x l)+2*linkSum d pool se s t o := by
  let f := project d se t o
  let k := unitedLinks d pool se s t o
  let g := (moves x l).flatMap (outerEdge d se s t o)
  have e := h.outer (moves_local (all x) (xs:=l) (fun _ _ => all _))
  have par (c) (u : ConstantOn c k) : flips c g=(c (f x) ^^ c (f y)) := by
    have b := e.path c u;rw [last] at b;exact b
  have cover : Covers ((x::l).map f) [f x] (g++k) := by
    intro c init split v m
    obtain ⟨u,hit,rfl⟩ := List.mem_map.mp m
    have p := (constant_join ..).mp split
    exact (e.constant c p.2 p.1 u hit).trans (init _ (.head _))
  obtain ⟨path,finish,full,b⟩ := pay_open d cover par
  let travel := path.filter (fun v => decide (v ∈ X))
  refine ⟨travel++[f y],Route.via_endpoint ..,?_,?_,?_⟩
  · intro v m
    rcases List.mem_append.mp m with u|u
    · exact of_decide_eq_true (List.mem_filter.mp u).2
    · rw [List.mem_singleton] at u;exact u.symm ▸ right
  · intro v m u
    rcases List.mem_cons.mp (full (List.mem_map.mpr ⟨_,m,rfl⟩)) with q|q
    · exact List.mem_cons.mpr (.inl q)
    · exact .tail _ (List.mem_append_left _ (List.mem_filter.mpr ⟨q,decide_eq_true u⟩))
  · have c := via_subsequence d (f x) (f y) (show travel.Sublist path from List.filter_sublist)
    rw [via_exact d _ _ path,finish,d.diag,Rat.add_zero] at c
    unfold k at b
    rw [link_bill] at b
    exact Rat.le_trans c b

end OnlineRTSP.Geo
