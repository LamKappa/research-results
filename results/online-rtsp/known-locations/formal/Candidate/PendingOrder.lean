import Candidate.FinishRide
import Candidate.RemainingJobs
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}


def collectLeft (d : Space V) (se : List (Ball V)) (t : Stage V)
    (left : V → List V) (x : V) :=
  if (house d se t x).isSome then left x else []

def jobsAt (d : Space V) (se : List (Ball V)) (t : Stage V) (done : List V)
    (left : V → List V) (x : V) :=
  (if x ∈ done then [] else [x]) ++ collectLeft d se t left x

def restOrder (d : Space V) (se : List (Ball V)) (t : Stage V) (done : List V)
    (left : V → List V) (H : List V) :=
  H.flatMap (jobsAt d se t done left)

theorem boundary_center (h : Geometry d pool o se s t K) (m : x ∈ backbone d pool se t o) :
    project d se t o y=x ↔ y=x ∨ ∃ a, house d se t x=some a ∧ house d se t y=some a := by
  have eq := (back_iff.mp m).2
  constructor
  · intro z
    cases p : house d se t y with
    | none => rw [project,p] at z;exact .inl z
    | some a =>
      have hit := h.assembly.coarse.ok.label p
      have u := (project_eq p o).symm.trans z
      exact .inr ⟨a,(paired_back h.assembly m hit).mpr u,rfl⟩
  · rintro (rfl|⟨a,b,u⟩)
    · exact eq
    · exact (project_eq u o).trans ((project_eq b o).symm.trans eq)

theorem Outstanding.attached (c : Outstanding d pool se t o done left)
    (h : Geometry d pool o se s t K) (m : x ∈ backbone d pool se t o) :
    y ∈ collectLeft d se t left x ↔
    project d se t o y=x ∧ y ∈ pool ∧ y≠x ∧ y ∉ done := by
  rw [boundary_center h m,collectLeft]
  cases e : house d se t x with
  | none => simp;grind
  | some a =>
    have k := h.assembly.coarse.ok.label e
    have p := (paired_back h.assembly m k).mp e
    simp only [Option.isSome_some,ite_true,← p,c.status a k,cell_iff]
    grind

theorem Outstanding.jobs (c : Outstanding d pool se t o done left)
    (h : Geometry d pool o se s t K) (m : x ∈ backbone d pool se t o) :
    y ∈ jobsAt d se t done left x ↔ project d se t o y=x ∧ y ∈ pool ∧ y ∉ done := by
  have v := back_iff.mp m
  rw [jobsAt,List.mem_append,c.attached h m]
  split <;> simp only [List.mem_singleton,List.not_mem_nil,false_or] <;> grind

theorem Outstanding.simple (c : Outstanding d pool se t o done left)
    (h : Geometry d pool o se s t K) (m : x ∈ backbone d pool se t o) :
    (jobsAt d se t done left x).Nodup := by
  have no : x ∉ collectLeft d se t left x :=
    fun w => ((c.attached h m).mp w).2.2.1 rfl
  have nd : (collectLeft d se t left x).Nodup := by
    rw [collectLeft]
    cases e : house d se t x with
    | none => exact .nil
    | some a =>
      have k := h.assembly.coarse.ok.label e
      have q := c.unique _ k
      rw [(paired_back h.assembly m k).mp e] at q;exact q
  rw [jobsAt];split
  · exact nd
  · exact List.nodup_cons.mpr ⟨no,nd⟩

end OnlineRTSP.Geo
