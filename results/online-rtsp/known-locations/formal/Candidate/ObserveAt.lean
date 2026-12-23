import Candidate.LocateLate
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}


structure VisitsSince (d : Space V) (o : V) (H : List V) (start : Rat)
    (look : V → Rat) : Prop where
  pos : 0 ≤ start
  reached : ∀ y ∈ H, start+d.d o y ≤ look y

def WaitsFor (f : V → V) (r : V → Rat) (o : V) (H X : List V) (look : V → Rat) :=
  ∀ y ∈ X, y≠o → y ∈ H ∧ ∃ z, f z=y ∧ look y < r z

omit [DecidableEq V] in
theorem VisitsSince.valid (h : VisitsSince d o H start look) (m : x ∈ H) : 0 ≤ look x := by
  have := h.pos;have := h.reached _ m;have := d.pos o x;grind

theorem following (clock : Dated d r pool o C p) (all : ∀ v, v ∈ pool)
    (eq : p=prior++v::tail) (reach : VisitsSince d o H start look)
    (needs : WaitsFor (project d se t o) r o H X look)
    (no : ∀ z ∈ prior, ¬noticedLater (project d se t o) H look z) (m : y ∈ X) (off : y≠o) :
    ∃ z ∈ v.1::roadList o tail, project d se t o z=y := by
  obtain ⟨live,z,point,late⟩ := needs _ m off
  obtain ⟨u,l,e,b⟩ := clock.pin all (reach.valid live) late
  have w : noticedLater (project d se t o) H look u := by rw [noticedLater,e,point];exact ⟨live,b⟩
  rw [eq] at l
  have j := (List.mem_append.mp l).resolve_left (fun i => no _ i w)
  refine ⟨u.1,?_,by rw [e,point]⟩
  exact List.mem_append_left [o] (show u.1 ∈ (v::tail).map Prod.fst from List.mem_map.mpr ⟨_,j,rfl⟩)

theorem Geometry.known_bill (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (reach : VisitsSince d o H start look)
    (needs : WaitsFor (project d se t o) r o H X look)
    (root : o ∈ X) (nd : X.Nodup) (near : Near d X o line)
    (cap : C ≤ finish) (hold : start+via d o o line ≤ finish) :
    sumOn (labelList se t) (timesDue d se t o H look p)+via d o o line ≤ finish-start+8*tau*C := by
  rcases first_alarm (noticedLater (project d se t o) H look) p with no|⟨prior,v,tail,eq,no,trip⟩
  · have zero (a : Ball V) : timesDue d se t o H look p a=0 := by
      rw [bill_suffix clock (List.append_nil p).symm no]
      split <;> rfl
    rw [sumOn_congr _ (fun a _ => zero a),all_zero]
    have := Rat.mul_nonneg (Rat.le_of_lt tau_pos) clock.nonneg;grind
  · let l := roadList o tail
    let x := project d se t o v.1
    have src : Source d o pool (roadList o p) v.1 l :=
      ⟨all,clock.trip,behind_stamp o eq,Route.via_endpoint ..,nn_sum (fun _ _ => d.pos ..)⟩
    have dst : Destination d o pool se t v.1 l [x] X line := by
      refine ⟨rfl,root,?_,nd,fun _ _ => all _,near⟩
      intro y m
      by_cases e : y=o
      · exact .inl (List.mem_cons.mpr (.inl e))
      · exact .inr (following clock all eq reach needs no m e)
    have bill (a : Ball V) (_m : a ∈ labelList se t) :
        timesDue d se t o H look p a ≤ areaI d se t (moves v.1 l) a := by
      rw [bill_suffix clock eq no]
      split
      · exact timed_le ..
      · exact nn_sum (fun _ _ => internal_positive ..)
    obtain ⟨m,r⟩ := trip
    have arrive : start+length d o [x] ≤ v.2 := by
      have q := reach.reached x m
      change look x < v.2 at r
      rw [next_length,empty_length];grind
    have enough := h.at_release src dst (actual_work bill) arrive (clock_suffix clock eq) clock.length
    exact Rat.le_trans enough (by grind)

end OnlineRTSP.Geo
