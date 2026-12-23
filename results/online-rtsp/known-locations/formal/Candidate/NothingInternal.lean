import Candidate.StartingGroups
import Candidate.TimedOptimal
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}

def lastDate (pool : List V) (r : V→Rat) := (pool.map r).foldr max 0

def lastSweep (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (line : List V) (r : V→Rat) :=
  Drive.finishAt d r o o (lastDate pool r) ((longJobs d pool se t o line).flatMap requirements)

omit [DecidableEq V] in
theorem last_date_ok (pool : List V) (r : V → Rat) :
    0≤lastDate pool r ∧ ∀ x∈pool, r x≤lastDate pool r := by
  have a := (Route.Tariff.maxFold (pool.map r) 0 (lastDate pool r)).mp Rat.le_refl
  exact ⟨a.1, fun x m => a.2 _ (List.mem_map.mpr ⟨_,m,rfl⟩)⟩

omit [DecidableEq V] in
theorem all_released {r' : V→Rat} (same : Drive.See r r' time) (full : ∀ v,v∈pool)
    (e : lastDate pool r≤time) : r=r' := by
  funext x
  exact same.equal (Rat.le_trans ((last_date_ok pool r).2 x (full x)) e)

theorem last_known (d : Space V) (se : List (Ball V)) (t : Stage V) (o : V)
    (line : List V) (full : ∀ v,v∈pool) :
    Drive.Online (fun r => (lastSweep d pool se t o line r).2) := by
  intro r r' now same
  by_cases q : lastDate pool r≤now
  · rw [all_released same full q]
  have a : now<lastDate pool r' := by
    by_cases m : lastDate pool r'≤now
    · rw [all_released same.reverse full m] at m;contradiction
    · grind
  let xs := (longJobs d pool se t o line).flatMap requirements
  exact ((Drive.end_runs d r o o (lastDate pool r) xs).future (by grind)).trans
    ((Drive.end_runs d r' o o (lastDate pool r') xs).future a).symm

theorem low_sweep (h : Geometry d pool o se s t K)
    (full : ∀ x,x∈pool) (clock : Geo.Dated d r pool o C p)
    (near : Near d (backbone d pool se t o) o line) :
    let out := lastSweep d pool se t o line r
    Drive.Runs d r o 0 out.2 o out.1 ∧
    (Drive.done out.2).Perm pool ∧
    out.1≤C+via d o o line+3/2*totalPrice d pool se t := by
  have s0 := (h.long_support full near).2.1
  have ⟨n,obs⟩ := last_date_ok pool r
  have cap : lastDate pool r ≤ C := by
    apply (Route.Tariff.maxFold ..).mpr
    refine ⟨clock.nonneg,?_⟩
    intro x m
    obtain ⟨y,q,rfl⟩ := List.mem_map.mp m
    exact clock.released full y
  dsimp only [lastSweep]
  refine ⟨(Drive.end_runs ..).starts n,?_,?_⟩
  · rw [Drive.visited_end];exact s0
  · have v := Drive.end_limit d o o (lastDate pool r)
      (l:=(longJobs d pool se t o line).flatMap requirements)
      (fun x _ => clock.released full x)
    have e := h.fresh full
    have z := closing_price h near.1.subset (near.1.symm.nodup (h.nd.filter _)) []
      (allRings d pool se t o)
    have f : oldSum d se t o (allRings d pool se t o)≤3/2*totalPrice d pool se t := by
      rw [oldSum,totalPrice,←sum_left];exact sumOn_mono _ e.cap
    refine Rat.le_trans v ?_
    rw [longJobs,inventory_jobs];grind

end OnlineRTSP.Geo

