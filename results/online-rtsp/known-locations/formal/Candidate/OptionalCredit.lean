import Candidate.FirstPlan
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}

variable {j : Drive.Journal V} {c : Cell}

variable {w : Nat}

theorem paid_skip (h : Geometry d pool o se s t (2*sparseFactor J)) (all : ∀ v, v ∈ pool)
    (m : Planned d pool se t o c line path C)
    (law : AllowedTarget w (via d o o line) c.target)
    (a : Sailed d pool se s t o (firstSites o (proportion c.target) path)
      (proportion c.target) (basis c.target) r j)
    (price : c.target.price≠0) :
    let cut := secondPass d pool se t o path (Drive.done j.2.1) (proportion c.target) J
    via d o o path-via d o o cut ≤
      penalty c.target*savedAll d pool se t o (firstSites o (proportion c.target) path)
        (Drive.reads j) r+Route.trackSlack*C := by
  let cut := secondPass d pool se t o path (Drive.done j.2.1) (proportion c.target) J
  obtain ⟨nn,v⟩ := positive_price price law
  have eq : firstSites o (proportion c.target) path=o::path := ite_eq_right (Rat.ne_of_gt nn)
  have f := (second_price h path (Drive.done j.2.1) (proportion c.target)).1.1
  have cov : (o::cut).Perm (keepVisited o (o::path) (activePoints d pool se t o (Drive.done j.2.1))) :=
    by rw [←eq];exact f
  rw [eq] at a
  have charge := deletion_price a h all law.1 cov
  have pay := Rat.mul_le_mul_of_nonneg_left charge (nonneg_penalty law)
  have incl : cut ⊆ backbone d pool se t o := fun _ j0 =>
    (cut_set h _ _).2.2 (cov.subset (.tail _ j0))
  have cp := SweepRoute.compete m cut incl (Rat.ne_of_gt nn) (by grind)
  change via d o o path-via d o o cut ≤ _
  rw [eq];grind

theorem Planned.opportunity (m : Planned d pool se t o c line path C)
    (h : Geometry d pool o se s t (2*sparseFactor J)) (all : ∀ v, v ∈ pool)
    (near : Near d (backbone d pool se t o) o line)
    (law : AllowedTarget w (via d o o line) c.target)
    (a : Sailed d pool se s t o (firstSites o (proportion c.target) path)
      (proportion c.target) (basis c.target) r j) (left : V → List V) :
    let A := timedLaunch d pool se t o (Drive.done j.2.1) line J left c j.1
    let H := firstSites o (proportion c.target) path
    let cut := secondPass d pool se t o path (Drive.done j.2.1) (proportion c.target) J
    Deterministic.Opportunity A (savedAll d pool se t o H (Drive.reads j) r) (notVisited d pool se t o H)
      (via d o o H-via d o o cut) C := by
  let X := firstSites o (proportion c.target) path
  let Y := secondPass d pool se t o path (Drive.done j.2.1) (proportion c.target) J
  let A := timedLaunch d pool se t o (Drive.done j.2.1) line J left c j.1
  change Deterministic.Opportunity A _ _ _ _
  have y : A.y = if c.wing.openY then via d o o line -
      via d o o (resumeAt d pool se t o (Drive.done j.2.1) line J) else 0 := rfl
  unfold Deterministic.Opportunity
  change (if c.target.price=0 then _ else _)
  split
  · rename_i p0
    by_cases z : proportion c.target=0
    · exact .inl z
    have fee : penalty c.target=0 := by simp [penalty,p0];grind
    have same := SweepRoute.straight m z fee
    have nz : c.target.trial≠0 := by
      intro e;apply z;rw [proportion,e,Rat.natCast_ofNat];grind
    have openY : c.wing.openY=true := by simp [Cell.wing,p0,nz]
    right
    rw [y,ite_eq_left openY,(SweepRoute.listed m).2.2,same,firstSites,ite_eq_right z,
      all_miss near h,secondPass,firstSites,ite_eq_right z,full_kept near]
    exact ⟨rfl,rfl⟩
  · rename_i p0
    have openY : c.wing.openY=false := by simp [Cell.wing,p0]
    refine ⟨?_,(positive_price p0 law).2,?_,?_⟩
    · rw [y,openY];rfl
    · have cost := miss_price h m (allowed_zero law)
      have pos := Route.via_pos d o o Y
      change via d o o X - via d o o Y + penalty c.target*notVisited d pool se t o X ≤ via d o o line
      unfold X;grind
    · rw [(SweepRoute.listed m).2.2]
      exact paid_skip h all m law a p0
end OnlineRTSP.Geo
