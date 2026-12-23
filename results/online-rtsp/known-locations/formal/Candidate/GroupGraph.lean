import Candidate.ProjectedWalk
import Candidate.SpanEquivalence
namespace OnlineRTSP.Geo
open Network

variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}


def links (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V) (a : Ball V) :=
  spanning (contacts d pool se s t o a) (center d se t o a) (fare d)

def unitedLinks (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V) :=
  (labelList se t).flatMap (links d pool se s t o)

theorem link_bill (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V) (o : V) :
    sumOn (unitedLinks d pool se s t o) (fare d) = linkSum d pool se s t o := by
  rw [unitedLinks,sum_flat];rfl

theorem Geometry.constant (h : Geometry d pool o se s t K) {p : V → Bool}
    (fixed : ConstantOn p (links d pool se s t o a)) (m : x ∈ cell d pool se t a) :
    p (project d se s o x)=p (center d se t o a) := by
  have h0 := h.assembly
  have hit := h0.coarse.ok.label (cell_iff.mp m).2
  have g := (spanning_valid ((h.nd.filter _).filter _) (h0.center hit) (fare d)).2.1
  exact same_color g fixed _ (h0.image m)

def restrictTo (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V) (a : Ball V) (v : V) :=
  if house d se t v=some a then v else center d se t o a

def innerEdge (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (a : Ball V) (e : Edge V) : Graph V :=
  if house d se t e.1=some a then
    if house d se t e.2=some a then [e] else [(e.1,project d se s o e.1)]
  else if house d se t e.2=some a then [(project d se s o e.2,e.2)] else []

theorem Geometry.inner {g : Graph V} (h : Geometry d pool o se s t K)
    (a : Ball V) (loc : Local pool g) :
    Substitute (links d pool se s t o a) g (restrictTo d se t o a) (innerEdge d se s t o a) := by
  constructor
  intro p fixed e m
  have q := loc e m
  rw [innerEdge,restrictTo,restrictTo]
  by_cases l : house d se t e.1=some a
  · rw [ite_eq_left l,ite_eq_left l];split
    · simp [flips,Join.toggle_cons,Join.empty_toggle]
    · have eq := h.constant fixed (cell_iff.mpr ⟨q.1,l⟩)
      rw [flips_at,eq];simp [flips,Join.empty_toggle]
  · rw [ite_eq_right l,ite_eq_right l];split
    · rename_i r
      have eq := h.constant fixed (cell_iff.mpr ⟨q.2,r⟩)
      rw [flips_at,eq];simp [flips,Join.empty_toggle]
    · simp [flips,Join.empty_toggle]

def outerEdge (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (e : Edge V) : Graph V :=
  if sameCell d se t e.1 e.2 then [] else [(project d se s o e.1,project d se s o e.2)]

theorem Geometry.outerPoint (h : Geometry d pool o se s t K) {p : V → Bool}
    (fixed : ConstantOn p (unitedLinks d pool se s t o)) (m : x ∈ pool) :
    p (project d se s o x)=p (project d se t o x) := by
  cases v : house d se t x with
  | some a =>
    have hit := h.assembly.coarse.ok.label v
    have f := flat_concat.mp fixed a hit
    rw [project_eq v]
    exact h.constant f (cell_iff.mpr ⟨m,v⟩)
  | none =>
    have old : house d se s x=none := by
      cases r : house d se s x with
      | none => rfl
      | some a =>
        obtain ⟨i,mem,p,z⟩ := housed r
        have w := h.assembly.coarse.separate.owns mem (Rat.le_trans p
          (h.assembly.after.rad h.assembly.data mem))
        rw [v] at w;contradiction
    rw [project,project,v,old];rfl

theorem Geometry.outer {g : Graph V} (h : Geometry d pool o se s t K) (loc : Local pool g) :
    Substitute (unitedLinks d pool se s t o) g (project d se t o) (outerEdge d se s t o) := by
  constructor
  intro p fixed e m
  have q := loc e m
  rw [outerEdge]
  split
  · rename_i hit
    obtain ⟨a,u,v⟩ := together.mp hit
    rw [project_eq u,project_eq v];simp [flips,Join.empty_toggle]
  · rw [flips_at,h.outerPoint fixed q.1,h.outerPoint fixed q.2]
    simp [flips,Join.empty_toggle]

end OnlineRTSP.Geo
