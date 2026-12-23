import Candidate.ServiceStop
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {r' : V → Rat} {f0 : Drive.Stops V}


def processed (H : List V) (f : Drive.Stops V) (r look : V → Rat) :=
  H.flatMap fun x => Drive.done (f r x (look x)).2

theorem first_on (e : house d se t x=some a) (s : Stage V) (pool : List V)
    (o : V) (r : V → Rat) (q : Rat) (time : Rat) :
    Drive.done (stopAt d pool se s t o q r x time).2 =
      (if r x ≤ time then [x] else [])++(playFirst d pool se s t o a r time q).1 := by
  rw [stopAt,e]
  change Drive.done (visitAt d pool se s t o q a r x time).2=_
  dsimp only [visitAt]
  rw [Drive.done_append,Drive.carry_done,Drive.center_done]

theorem first_off (e : house d se t x=none) (s : Stage V) (pool : List V)
    (o : V) (r : V → Rat) (q : Rat) (time : Rat) :
    Drive.done (stopAt d pool se s t o q r x time).2 =
      if r x ≤ time then [x] else [] := by
  rw [stopAt,e];exact Drive.center_done ..

theorem preimage_work (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (inside : x ∈ backbone d pool se t o)
    (r : V → Rat) (time : Rat) :
    let jobs := Drive.done (stopAt d pool se s t o q r x time).2
    jobs.Nodup ∧ (∀ y ∈ jobs, project d se t o y=x ∧ r y ≤ time) := by
  have eq := (back_iff.mp inside).2
  cases b : house d se t x with
  | none =>
    rw [first_off b];split
    · exact ⟨by simp,fun y m => by rw [List.mem_singleton.mp m];exact ⟨eq,by assumption⟩⟩
    · simp
  | some a =>
    have hit := h.assembly.coarse.ok.label b
    have z := (paired_back h.assembly inside hit).mp b
    let task := playFirst d pool se s t o a r time q
    have clean := (first_legal h all hit nn r time)
    have pre : task.1 ⊆ firstRing d pool se t o a :=
      fun _ m => clean.partition.subset (List.mem_append_left _ m)
    have nd : task.1.Nodup := (List.nodup_append.mp
      (clean.partition.symm.nodup (ring_valid h all hit).2.1)).1
    have not0 : x ∉ task.1 := by rw [←z];exact fun m => (ring_valid h all hit).2.2.2.1 (pre m)
    rw [first_on b]
    refine ⟨?_,?_⟩
    · split
      · exact List.nodup_cons.mpr ⟨not0,nd⟩
      · exact nd
    · intro y m
      rcases List.mem_append.mp m with a0|v
      · split at a0
        · rw [List.mem_singleton.mp a0];exact ⟨eq,by assumption⟩
        · contradiction
      · have data := (left_full h all hit).mp (pre v)
        have py := (cell_iff.mp data.1).2
        have late := clean.early y v
        unfold laterThan at late
        exact ⟨(project_eq py o).trans z,by grind⟩

theorem process_unique (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (nn : 0 ≤ q) (sub : H ⊆ backbone d pool se t o) (clean : H.Nodup)
    (r look : V → Rat) :
    (processed H (stopAt d pool se s t o q) r look).Nodup := by
  unfold processed
  induction H with
  | nil => simp
  | cons x H ih =>
    obtain ⟨miss,n⟩ := List.nodup_cons.mp clean
    rw [List.flatMap_cons]
    have a := preimage_work h all nn (sub (.head _)) r (look x)
    refine List.nodup_append.mpr ⟨a.1,ih (fun _ m => sub (.tail x m)) n,?_⟩
    intro y m z b eq
    obtain ⟨j,k,e⟩ := List.mem_flatMap.mp b
    have f := preimage_work h all nn (sub (.tail x k)) r (look j)
    have := (a.2 y m).1
    have := (f.2 z e).1
    grind

end OnlineRTSP.Geo
