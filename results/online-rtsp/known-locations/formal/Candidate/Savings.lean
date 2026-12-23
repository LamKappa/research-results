import Candidate.Decay
namespace OnlineRTSP.Route
open Network

variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}


theorem choose_split (A : Accuracy) (j : Nat) (h : Visits P X w) :
    SplitCase A P X j w := by
  have zero := work_nn P.space w
  by_cases empty : X=[]
  · subst X
    apply SplitCase.easy
    have e : Geo.diameter P.space []=0 := rfl
    rw [e,Rat.mul_zero]
    exact Rat.mul_nonneg (A.bound j) zero
  obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨o,root,y,far,diam⟩ := Geo.diameter_hits P.space m
  obtain ⟨cells,t⟩ := order_levels (P.space.d o) X o root (P.space.diag _)
    (P.space.pos o) (Geo.diameter_nonneg _ _)
  by_cases busy : ∀ z ∈ cells, 0<countCross (side (P.space.d o) z.1) w
  · cases j with
    | zero =>
      have c := Rat.le_trans (t.crossed busy) (t.lower h)
      have u := Rat.mul_le_mul_of_nonneg_left c (by have := A.nonneg;grind : 0 ≤ 2*A.K)
      exact .easy (Rat.le_trans u (Rat.mul_le_mul_of_nonneg_right A.base zero))
    | succ j =>
      by_cases small : 2*A.K*Geo.diameter P.space X ≤ A.eps*work P.space w
      · exact .easy (Rat.le_trans small (Rat.mul_le_mul_of_nonneg_right (A.floor _) zero))
      let keys := cuts (P.space.d o) w A.q cells
      have short : keys.length ≤ X.length := by
        unfold keys cuts
        rw [List.length_map]
        exact Nat.le_trans (List.length_filter_le ..) t.bounded
      exact .gains j rfl o root keys short (t.chain w A.q)
        (A.save j zero (saved_nn ..) (paid_balance ..) (t.capture h busy) (Rat.not_le.mp small))
  · have miss : ∃ z ∈ cells, countCross (side (P.space.d o) z.1) w=0 := by
      apply Classical.byContradiction
      intro no
      exact busy (fun z m => Nat.pos_of_ne_zero (fun hz => no ⟨z,m,hz⟩))
    obtain ⟨z,r,none⟩ := miss
    have mark : z.1 ∈ cells.map Prod.fst := List.mem_map.mpr ⟨_,r,rfl⟩
    obtain ⟨f,g⟩ := cut_size t mark ⟨y,far,diam⟩
    exact .free o z.1 root (t.sites z r).1 f g none

theorem divide_free (h : Visits P X w) (size : w.length ≤ k+1)
    (left : 0<(X.filter c).length) (right : 0<(X.filter (fun v => !c v)).length)
    (empty : countCross c w=0) (split : Division c w u v e) :
    e=[] ∧ u.length ≤ k ∧ v.length ≤ k ∧
    work P.space w=work P.space u+work P.space v := by
  have openLeft := h.restrict split.first
  have openRight := h.restrict split.second
  obtain ⟨_,m⟩ := List.exists_mem_of_length_pos left
  obtain ⟨_,n⟩ := List.exists_mem_of_length_pos right
  have := openLeft.nonempty m;have := openRight.nonempty n
  have := split.pieces
  have same : e=[] := List.eq_nil_of_length_eq_zero (by rw [←split.cut.length_eq];exact empty)
  exact ⟨same,by omega,by omega,by rw [split.order.total,same];simp [sumOn,Rat.zero_add]⟩

end OnlineRTSP.Route
