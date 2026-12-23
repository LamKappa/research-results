import Engine
import StaticCore.MinimumPairs

namespace UnknownLocations
namespace Static
open OnlineRTSP.Network

abbrev Table := List (List Rat)
def lookup (t : Table) (i j : Nat) := ((t[i]?.getD [])[j]?).getD 0
def get (t : Table) (n : Nat) (x y : Fin n) := lookup t x.val y.val

def Valid {n : Nat} (d : Fin n → Fin n → Rat) :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y, 0 ≤ d x y) ∧
    ∀ x y z, d x z ≤ d x y + d y z

instance {n : Nat} (d : Fin n → Fin n → Rat) : Decidable (Valid d) := by
  unfold Valid; infer_instance

def asSpace {n : Nat} (d : Fin n → Fin n → Rat) (v : Valid d) : Space (Fin n) :=
  ⟨d,v.1,v.2.1,v.2.2.1,v.2.2.2⟩

def route (t : Table) (n : Nat) : List Nat :=
  let d := get t (n+1)
  if h : Valid d then
    let l := List.finRange (n+1)
    (christofides l l 0 (asSpace d h)).map Fin.val
  else []

def solve (t : Table) := route t (t.length-1)

def site (r : List Job) (i : Fin (r.length+1)) : Job :=
  ((depot :: r)[i.val]?).getD depot

theorem atZero (r : List Job) : site r 0 = depot := rfl

theorem atMem (r : List Job) (i : Fin (r.length+1)) : site r i ∈ depot :: r := by
  have h : i.val < (depot :: r).length := i.isLt
  simp only [site,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem ..

theorem full (r : List Job) :
    (List.finRange (r.length+1)).map (site r) = depot :: r := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map,List.getElem_finRange]
  simp only [site,Fin.val_cast,List.getElem?_eq_getElem h2,Option.getD_some]

theorem raw (r : List Job) (i j : Fin (r.length+1)) :
    get (matrix r) (r.length+1) i j = dist (site r i) (site r j) := by
  have hi : i.val < (depot :: r).length := i.isLt
  have hj : j.val < (depot :: r).length := j.isLt
  simp only [get,lookup,matrix,site,List.getElem?_map,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]

theorem valid {r : List Job} (m : SiteMetric r) :
    Valid (get (matrix r) (r.length+1)) := by
  refine ⟨fun x => ?_,fun x y => ?_,fun x y => ?_,fun x y z => ?_⟩
  · rw [raw]; simp [dist]
  · rw [raw,raw]; exact UnknownLocations.symm _ _
  · rw [raw]; exact m.2.1 _ (atMem r x) _ (atMem r y)
  · rw [raw,raw,raw]; exact m.2.2 _ (atMem r x) _ (atMem r y) _ (atMem r z)

theorem pull {X Y : Type} [DecidableEq X] (f : X → Y) {xs : List X} {ys : List Y}
    (p : ys.Perm (xs.map f)) :
    ∃ zs : List X, zs.Perm xs ∧ zs.map f = ys := by
  induction ys generalizing xs with
  | nil =>
    have e := p.symm.eq_nil
    simp at e; subst xs; exact ⟨[],.refl _,rfl⟩
  | cons y ys ih =>
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_cons_self ..))
    have q := List.perm_cons_erase hx
    have z := p.trans (q.map f)
    rw [List.map_cons,ex] at z
    obtain ⟨l,pl,el⟩ := ih z.cons_inv
    exact ⟨x::l,(pl.cons _).trans q.symm,by simp only [List.map_cons,ex,el]⟩

theorem journey {r : List Job} (m : SiteMetric r) (x : Fin (r.length+1))
    (l : List (Fin (r.length+1))) :
    via (asSpace _ (valid m)) x 0 l = walk (site r x) (l.map (site r)) := by
  induction l generalizing x with
  | nil => rw [via_nil]; exact raw r x 0
  | cons a l ih => rw [via_step,List.map_cons,walk,ih]; exact congrArg (· + _) (raw _ _ _)

theorem plain : Plain (3/2) solve := by
  intro r m
  let d := asSpace _ (valid m)
  let l := List.finRange (r.length+1)
  let tour := christofides l l 0 d
  have hh : readTour solve r = tour.map (site r) := by
    have sz : (matrix r).length - 1 = r.length := by simp [matrix]
    unfold readTour solve
    rw [sz,route]
    simp only [valid m,↓reduceDIte,List.map_map]
    rfl
  obtain ⟨p,_,le,_⟩ := static_route d (r:=0) (vs:=l) (pool:=l)
    (List.mem_finRange _) (List.nodup_finRange _) List.mem_finRange (List.nodup_finRange _)
  have pm : (0::tour).Perm l := p.cons 0 |>.trans (List.perm_cons_erase (List.mem_finRange _)).symm
  have maps : l.map (site r) = depot :: r := full r
  rw [hh]
  constructor
  · have q := pm.map (site r)
    rw [maps,List.map_cons,atZero] at q
    exact q.cons_inv
  · intro path ord
    have q : (0::l.erase 0).Perm l := (List.perm_cons_erase (List.mem_finRange _)).symm
    have q' := q.map (site r)
    rw [maps,List.map_cons,atZero] at q'
    obtain ⟨zs,zp,ze⟩ := pull _ (ord.trans q'.cons_inv.symm)
    have z := le zs ((zp.cons 0).trans q)
    change via (asSpace _ (valid m)) 0 0 tour ≤ 3/2*via (asSpace _ (valid m)) 0 0 zs at z
    rwa [journey,journey,atZero,ze] at z

end Static

def unknownTSP := policy (3/2) Static.solve
theorem five_halves_unconditional {A : List Job} (M : Calendar A) :
    let s := unknownTSP A
    Executed s.quiet.log s.quiet.home ∧
    ((records s.quiet.log).map Visit.job).Perm A ∧
    s.quiet.log.length ≤ A.length ∧ 2*s.quiet.home ≤ 5*OPT A ∧
    s.sizes.length = A.length ∧ (∀ n ∈ s.sizes, n ≤ A.length) ∧
    (∀ v ∈ records s.quiet.log, Grid (denom A (3/2)) (3*dataBits A (3/2)+1) v.stamp) := by
  obtain ⟨a,b,c,d,e⟩ := online_transfer (by grind) Static.plain M
  exact ⟨a,b,c,by unfold unknownTSP; grind,e⟩

theorem five_halves_causal {A B : List Job} {t : Rat} (M : Calendar A)
    (N : Calendar (A ++ B)) (futureRows : ∀ y ∈ B, t < y.time) :
    byTime t (unknownTSP (A ++ B)).quiet.log = byTime t (unknownTSP A).quiet.log := by
  unfold unknownTSP policy
  rw [cached,cached]
  exact from_static_causal (by grind) Static.plain M N futureRows

#print axioms Static.plain
#print axioms five_halves_unconditional
#print axioms five_halves_causal
end UnknownLocations
