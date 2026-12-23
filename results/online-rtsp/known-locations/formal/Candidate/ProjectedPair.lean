import Candidate.ChoosePoint
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {L R : List V} {f : V → V}


def mustStay (pool : List V) (f : V → V) (r : V → Rat) (time : Rat) (x : V) :=
  pool.any fun v => decide (f v=x) && decide (time<r v)

theorem must_iff : mustStay pool f r time x=true ↔ ∃ v ∈ pool, f v=x ∧ time<r v := by
  simp [mustStay,List.any_eq_true]

theorem same_must {r' : V → Rat} (same : ∀ v, time<r v ↔ time<r' v) (pool : List V)
    (f : V → V) : mustStay pool f r time=mustStay pool f r' time := by
  funext x;rw [Bool.eq_iff_iff,must_iff,must_iff];simp only [same]

theorem Geometry.segments (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time)
    (sub : X ⊆ backbone d pool se t o) (home : o ∈ X)
    (cut : Junction (project d se t o) X o p time x L R) :
    ∃ u v,
      Route.Routing X (mustStay pool (project d se t o) r time) o (project d se t o x)
        (Route.joined o (project d se t o x) u v) ∧
      (∀ z ∈ o::(prefixAt p time).map Prod.fst, project d se t o z ∈ X →
        project d se t o z ∈ o::u) ∧
      length d o u ≤ externalUse d se s t o (moves o L)+2*linkSum d pool se s t o ∧
      length d (project d se t o x) v ≤ externalUse d se s t o (moves x R)+2*linkSum d pool se s t o := by
  have pivot := cut.visit
  have depot : project d se t o o ∈ X := by rw [atRoot];exact home
  obtain ⟨u,eu,pu,mu,du⟩ := h.open_piece all cut.first depot pivot
  obtain ⟨v,ev,pv,mv,dv⟩ := h.open_piece all cut.last pivot depot
  rw [atRoot] at eu mu du ev
  refine ⟨u,v,Route.joined_legal home pivot pu pv eu ev ?_ ?_,?_,du,dv⟩
  · intro y p
    have eq := (back_iff.mp (sub p)).2
    have hit := clock.trip.1 (all y)
    rw [cut.join] at hit
    rcases List.mem_append.mp (show y ∈ (o::L)++R from hit) with left|right
    · exact .inl (by have z := mu _ left (eq.symm ▸ p);rwa [eq] at z)
    · exact .inr (by have z := mv y (.tail _ right) (eq.symm ▸ p);rwa [eq] at z)
  · intro y inside need
    obtain ⟨z,m,rfl,late⟩ := must_iff.mp need
    exact mv z (cut.late z (clock.unseen pos m late) inside) inside
  · exact fun z m => mu z (cut.early m)

theorem external_join (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (a b : Graph V) :
    externalUse d se s t o (a++b)=externalUse d se s t o a+externalUse d se s t o b := by
  rw [externalUse,externalUse,externalUse,List.flatMap_append,sum_append]

theorem limit_link (h : Geometry d pool o se s t K) (clock : Dated d r pool o C p) :
    linkSum d pool se s t o ≤ tau*C :=
  Rat.le_trans (h.link o _ clock.trip.1 clock.trip.2.1)
    (Rat.mul_le_mul_of_nonneg_left clock.length (Rat.le_of_lt tau_pos))

theorem limit_cross (h : Geometry d pool o se s t K) (clock : Dated d r pool o C p)
    {g : Graph V} (part : g.Sublist (moves o (roadList o p))) :
    crossing d se s t o g ≤ 2*theta*C := by
  have w : crossing d se s t o g ≤ crossing d se s t o (moves o (roadList o p)) :=
    sub_cost _ (fun a => by
      have := d.pos a.1 (project d se s o a.1)
      have := d.pos a.2 (project d se s o a.2)
      rw [extra];split <;> grind) part
  exact Rat.le_trans w (Rat.le_trans (h.crossing clock.trip)
    (Rat.mul_le_mul_of_nonneg_left clock.length (by have := theta_pos;grind)))

omit [DecidableEq V] in
theorem Dated.nonneg (h : Dated d r pool o C p) : 0 ≤ C := by
  have y : 0 ≤ Network.length d o (roadList o p) := nn_sum (fun _ _ => d.pos ..)
  exact Rat.le_trans y h.length

theorem limit_out (h : Geometry d pool o se s t K) (clock : Dated d r pool o C p)
    {g : Graph V} (part : g.Sublist (moves o (roadList o p))) :
    externalUse d se s t o g + 4*linkSum d pool se s t o ≤ areaX d se t g + 6*tau*C := by
  have a := outside_total d se s t o g
  have b := limit_cross h clock part
  have u := limit_link h clock
  have f := Rat.mul_le_mul_of_nonneg_right large_ratio.2 clock.nonneg
  unfold theta at b;grind

end OnlineRTSP.Geo
