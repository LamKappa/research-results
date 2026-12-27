import Candidate.Offline2087.Flatten
import Candidate.Offline2087.Stops
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice

section Euler
variable {C V : Type} [DecidableEq C] [DecidableEq V]
    {l : Stops C V} {a b x y : V} {g h : Routes C V} {i : C} {f : Field C V} {S : V → Bool}

theorem path (q : Fits f S (ports l) g h) (j : Joined (paint g) a l b)
    (nd : (colors l).Nodup) (k : (i,x,y)∈l) :
    let r := pathOf x (paint h i)
    Walks (Island.offered (pins (ports l)) (paint h) i) x y r ∧
    via f.d x y r=Blocks.price f h i := by
  have left : x∈pins (ports l) i := (pins_iff k nd).mpr (.inl rfl)
  have right : y∈pins (ports l) i := (pins_iff k nd).mpr (.inr rfl)
  have w := j.trails k
  have u := q.links i x left y right (link_trail w)
  have d : parity (paint h i) x y := fun v => (q.parity i v).trans (w.odd v)
  have loca : Local (Island.offered (pins (ports l)) (paint h) i) (paint h i) :=
    fun e p => ⟨List.mem_append_right _ (endpoints _ _ p).1,
      List.mem_append_right _ (endpoints _ _ p).2⟩
  have c : Covers (Island.offered (pins (ports l)) (paint h) i) [x] (paint h i) := by
    intro T e t v m
    have s := e x (.head _)
    have pp (z) (v : z∈pins (ports l) i) : T z=true := by
      rcases (pins_iff k nd).mp v with rfl|rfl
      · exact s
      · exact (u _ t).symm.trans s
    rcases List.mem_append.mp m with r|r
    · exact pp _ r
    · exact constant_of_attached (q.valid.connected i) pp t _ r
  obtain ⟨z,_,_,p⟩ := euler_walk loca c d
  refine ⟨z,?_⟩
  rw [via_exact,z.ends,f.d.diag,Rat.add_zero]
  exact p (fare f.d) f.d.symm
end Euler

variable {n : Nat}
theorem client_in {l : List (Site n)} {i : Fin n} :
    i∈clients l ↔ some i∈l := by
  simp only [clients,List.mem_flatMap,Option.mem_toList];grind

theorem retain (l : List (Site n)) : ((clients l).map some).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    cases a with
    | none => exact .cons _ ih
    | some v => exact .cons_cons _ ih

theorem length_bound (I : Input n) (p : 0<upper I) (x : SiteOf I)
    (l : List (SiteOf I)) :
    Network.length (geometry (core I).d) x l ≤ Network.length (priced I p) x l*stepSize I := by
  rw [Network.length,Network.length,←sum_scale]
  exact sumOn_mono _ (fun _ _ => dominates _ _ _ _)

theorem step_bound (I : Input n) (p : 0<upper I) (x y : SiteOf I)
    (l : List (SiteOf I)) {u : Orders I} (s : (u.map some).Sublist (x::l)) :
    walkVia (core I).d x y u ≤ via (priced I p) x y l*stepSize I := by
  have k := via_subsequence (geometry (core I).d) x y s
  rw [via_step,(geometry (core I).d).diag,Rat.zero_add] at k
  exact Rat.le_trans k (length_bound I p x (l++[y]))

variable {m : Nat} {I : Input n}
theorem release_ok (a : m+1=1000000) (p : 0<upper I) (x : Fin (coreN I))
    (i : Color m) (h : rank (field m I p) ((field m I p).due (some x))≤rank (field m I p) i) :
    (core I).r x ≤ chrono I i := by
  obtain ⟨grid,_,_,eq⟩ := lattice_facts p
  have b : (core I).r x ≤ 1000000*timeGrid I := by
    rw [eq]
    have t := lastDate_spec (core I)
    have nn : 0≤tourLength (core I).d :=
      nn_sum (l:=moves none ((tour (core I).d).map some++[none])) (f:=fare (geometry (core I).d))
        (fun _ _ => (core I).d.nonneg ..)
    have := t.1 x;unfold upper waitTourCost;grind
  have eqm : (m:Rat)+1=1000000 := by
    have e := congrArg (fun k : Nat => (k:Rat)) a
    simpa only [Rat.natCast_add,Rat.natCast_ofNat] using e
  rw [←eqm] at b
  rw [rank_eq,rank_eq] at h
  exact (first_allowed_iff grid b i).mp h
end Offline2087.Root
