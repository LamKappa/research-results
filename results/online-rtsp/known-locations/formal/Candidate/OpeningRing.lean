import Candidate.PaidTrial
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}


def firstRing (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (a : Ball V) :=
  Stored.travel pool (cell d pool se t a) (center d se t o a) d

def spareFor (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (a : Ball V) (q : Rat) := 3/2*q*muAt d pool se t a

def readyNow (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (a : Ball V) (r : V → Rat) (time : Rat) :=
  (cell d pool se t a).all (fun z => decide (r z ≤ time))

theorem ready_iff : readyNow d pool se t a r time=true ↔ ∀ v ∈ cell d pool se t a, r v ≤ time := by
  simp [readyNow,List.all_eq_true]

def playFirst (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (a : Ball V) (r : V → Rat) (time q : Rat) :=
  let x := center d se t o a
  let l := firstRing d pool se t o a
  let bank := spareFor d pool se t a q
  let p := choiceAt d pool se s t o a r time l q bank
  if readyNow d pool se t a r time then (l,[])
  else if Excursion.outlay d x bank p ≤ via d x x l then p else ([],l)

def overTime (d : Space V) (o : V) (B : Rat) (l : List V) := max 0 (via d o o l-B)

def atCenter (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o : V) (a : Ball V) (r : V → Rat) (time : Rat) :=
  if r (center d se t o a) ≤ time then [center d se t o a] else []

theorem ring_valid (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool)
    (hit : a ∈ labelList se t) :
    let x := center d se t o a
    let l := firstRing d pool se t o a
    let region := cell d pool se t a
    let μ := muAt d pool se t a
    l.Perm (region.erase x) ∧ l.Nodup ∧ l ⊆ region ∧ x ∉ l ∧ μ ≤ via d x x l ∧ via d x x l ≤ 3/2*μ := by
  have entry := (contact_iff.mp (h.assembly.center hit)).1
  have nd : (cell d pool se t a).Nodup := h.nd.filter _
  obtain ⟨ok,p,b,_⟩ := Price.prices_for_tour full h.nd nd entry d
  exact ⟨ok,ok.symm.nodup (nd.erase _),fun _ m => List.mem_of_mem_erase (ok.subset m),
    fun m => (nd.mem_erase_iff.mp (ok.subset m)).1 rfl,p,b⟩

theorem left_full (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool)
    (hit : a ∈ labelList se t) :
    x ∈ firstRing d pool se t o a ↔ x ∈ cell d pool se t a ∧ x≠center d se t o a := by
  have nd : (cell d pool se t a).Nodup := h.nd.filter _
  rw [(ring_valid h full hit).1.mem_iff,nd.mem_erase_iff,and_comm]

theorem cover_when_ready (h : Geometry d pool o se s t K) (full : ∀ v, v ∈ pool)
    (hit : a ∈ labelList se t) (all : readyNow d pool se t a r time=true) :
    Excursion.Duties (firstRing d pool se t o a) (laterThan r time) (firstRing d pool se t o a,[]) := by
  refine ⟨by simp,?_⟩
  intro z m
  have e := ready_iff.mp all z ((left_full h full hit).mp m).1
  exact decide_eq_false (by grind)

end OnlineRTSP.Geo
