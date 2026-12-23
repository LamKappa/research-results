import Candidate.PrepareStops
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

def allRings (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o x : V) :=
  match house d se t x with
  | none => []
  | some a => firstRing d pool se t o a

def allBases (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (x : V) :=
  match house d se t x with
  | none => 0
  | some a => 3/2*muAt d pool se t a

def longJobs (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (line : List V) :=
  inventoryList d se t [] (allRings d pool se t o) (allBases d pool se t) (o::line)

theorem Geometry.fresh (h : Geometry d pool o se s t K) (full : ∀ x,x∈pool) :
    Outstanding d pool se t o [] (allRings d pool se t o) := by
  constructor
  · intro a m;rw [allRings,first_centered h m];exact (ring_valid h full m).2.1
  · intro a m x
    rw [allRings,first_centered h m,left_full h full m]
    simp
  · intro a m;rw [oldLength,allRings,first_centered h m]
    exact (ring_valid h full m).2.2.2.2.2

theorem Geometry.bases (h : Geometry d pool o se s t K) (full : ∀ x,x∈pool)
    (x : V) :
    0≤allBases d pool se t x ∧
    via d x x (collectLeft d se t (allRings d pool se t o) x)≤allBases d pool se t x ∨
    x∉backbone d pool se t o := by
  by_cases e : x∈backbone d pool se t o
  · left
    have ok : via d x x (collectLeft d se t (allRings d pool se t o) x)≤allBases d pool se t x := by
      cases v : house d se t x with
      | none =>
        simp only [collectLeft,v,Option.isSome_none,Bool.false_eq_true,ite_false,
          allBases,via_nil,d.diag,Rat.le_refl]
      | some a =>
        have m := h.assembly.coarse.ok.label v
        have k := (paired_back h.assembly e m).mp v
        have u := (ring_valid h full m).2.2.2.2.2
        rw [k] at u
        simp only [collectLeft,allRings,allBases,v,Option.isSome_some,ite_true]
        exact u
    exact ⟨Rat.le_trans (Route.via_pos ..) ok,ok⟩
  · exact .inr e

theorem Geometry.long_support (h : Geometry d pool o se s t K) (full : ∀ x,x∈pool)
    (near : Near d (backbone d pool se t o) o line) :
    LocatedList d pool se t o (partsAt d pool se t) (longJobs d pool se t o line) ∧
    ((longJobs d pool se t o line).flatMap requirements).Perm pool ∧
    sizeOfList (longJobs d pool se t o line)=3/2*totalPrice d pool se t := by
  have sub := near.1.subset
  have nd := near.1.symm.nodup (h.nd.filter _)
  have u := h.fresh full
  refine ⟨u.locates h full nd sub (fun x e => ((h.bases full x).resolve_right
    (fun n => n (sub e))).1),?_,?_⟩
  · rw [longJobs,inventory_jobs]
    exact complete_jobs u h full List.nodup_nil nd sub
      (fun _ m => near.1.symm.subset (active_subset d pool se t o _ m))
  · rw [longJobs,sizeOfList,inventoryList,sum_map]
    change sumOn (o::line) (allBases d pool se t)=_
    rw [split_by_group h.assembly nd sub (allBases d pool se t)
      (by intro x _ e;rw [allBases,e]),totalPrice,←sum_left]
    apply sumOn_congr;intro a m
    rw [ite_eq_left (near.1.symm.subset (membership h m)),allBases,first_centered h m]

end OnlineRTSP.Geo

