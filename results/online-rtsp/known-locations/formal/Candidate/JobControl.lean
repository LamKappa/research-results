import Candidate.CompletedSet
import Candidate.SweepEntry
import Candidate.RemainingJobs
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {r' : V → Rat} {f0 : Drive.Stops V}


def keptOrders (d : Space V) (se : List (Ball V)) (t : Stage V)
    (rule : Ball V → List V × List V) (y : V) :=
  ((house d se t y).map (fun a => (rule a).2)).getD []

theorem kept_center {rule : Ball V → List V × List V}
    (h : Pairing d pool se s t o) (hit : a ∈ labelList se t) :
    keptOrders d se t rule (center d se t o a)=(rule a).2 := by
  rw [keptOrders,(cell_iff.mp (contact_iff.mp (h.center hit)).1).2];rfl

theorem processed_iff (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (sub : H ⊆ backbone d pool se t o) (r look : V → Rat) (y : V) :
    let x := project d se t o y
    y ∈ processed H (stopAt d pool se s t o q) r look ↔
      x ∈ H ∧ y ∈ Drive.done (stopAt d pool se s t o q r x (look x)).2 := by
  constructor
  · intro p;obtain ⟨x,m,n⟩ := List.mem_flatMap.mp p
    have eq := ((preimage_work h all nn (sub m) r (look x)).2 y n).1
    rw [eq];exact ⟨m,n⟩
  · exact fun z => List.mem_flatMap.mpr ⟨_,z.1,z.2⟩

theorem actual_first (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (sub : H ⊆ backbone d pool se t o) (r look : V → Rat) (hit : a ∈ labelList se t)
    (m : x ∈ firstRing d pool se t o a) :
    x ∈ processed H (stopAt d pool se s t o q) r look ↔
    x ∈ (groupMoves d pool se s t o H look r q a).1 := by
  have ⟨p,no⟩ := (left_full h all hit).mp m
  have e := (cell_iff.mp p).2
  have g := (cell_iff.mp (contact_iff.mp (h.assembly.center hit)).1).2
  have u := processed_iff h all nn sub r look x
  dsimp only at u
  rw [u,project_eq e,first_on g,groupMoves]
  by_cases k : center d se t o a ∈ H <;> simp [k,no]

theorem first_status (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (sub : H ⊆ backbone d pool se t o) (r look : V → Rat) (hit : a ∈ labelList se t) :
    let moves := groupMoves d pool se s t o H look r q a
    let done := processed H (stopAt d pool se s t o q) r look
    (moves.2).Nodup ∧ (∀ x, x ∈ moves.2 ↔ x ∈ cell d pool se t a ∧ x≠center d se t o a ∧ x ∉ done) := by
  let m := groupMoves d pool se s t o H look r q a
  have perm0 : (m.1++m.2).Perm (firstRing d pool se t o a) := by
    unfold m groupMoves;dsimp only;split
    · exact (first_legal h all hit nn r _).partition
    · exact List.Perm.refl _
  obtain ⟨_,n,q0⟩ := List.nodup_append.mp (perm0.symm.nodup (ring_valid h all hit).2.1)
  refine ⟨n,?_⟩
  intro x
  have z := left_full (x:=x) h all hit
  constructor
  · intro w
    have a0 := perm0.subset (List.mem_append_right _ w)
    have k := z.mp a0
    refine ⟨k.1,k.2,?_⟩
    intro v;exact q0 _ ((actual_first h all nn sub r look hit a0).mp v) _ w rfl
  · rintro ⟨m1,m2,p0⟩
    have v := z.mpr ⟨m1,m2⟩
    exact (List.mem_append.mp (perm0.symm.subset v)).resolve_left
      (fun w => p0 ((actual_first h all nn sub r look hit v).mpr w))

end OnlineRTSP.Geo
