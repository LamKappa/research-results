import Candidate.WinningPair
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {x y o : V}

theorem Station.projects (h : Station d se s) (e : Basis pool se) (ro : o ∈ pool) (m : x ∈ pool) :
    project d se s o x ∈ pool ∧ house d se s (project d se s o x)=house d se s x ∧
      project d se s o (project d se s o x)=project d se s o x := by
  cases z : house d se s x with
  | none =>
    have r : project d se s o x=x := by rw [project,z];rfl
    rw [r,z,r];exact ⟨m,rfl,rfl⟩
  | some a =>
    have q := cell_iff.mp (h.ok.centered e h.separate ro (h.ok.label z))
    rw [project_eq z,project_eq q.2];exact ⟨q.1,q.2,rfl⟩

theorem Station.displacement (h : Station d se s) (e : Basis pool se) (ro : o ∈ pool) (m : x ∈ pool)
    (external : sameCell d se s x y=false) :
    d.d x (project d se s o x) ≤ charge d pool se s x y := by
  rw [charge,external,ite_eq_right (by decide)]
  cases z : house d se s x with
  | none =>
    rw [project,z];change d.d x x ≤ 0;rw [d.diag];exact Rat.le_refl
  | some a =>
    rw [project_eq z]
    exact diameter_bound d (cell_iff.mpr ⟨m,z⟩) (h.ok.centered e h.separate ro (h.ok.label z))

theorem same_exchange : sameCell d se s x y=sameCell d se s y x := by
  rw [Bool.eq_iff_iff,together,together];grind

theorem Station.payment (h : Station d se s) (e : Basis pool se) (ro : o ∈ pool)
    (m : x ∈ pool) (k : y ∈ pool) :
    d.d (project d se s o x) (project d se s o y) ≤
      d.d x y-(if joint d se s x y then d.d x y else 0)+
        (charge d pool se s x y+charge d pool se s y x) := by
  rw [h.separate.joint]
  cases z : sameCell d se s x y with
  | true =>
    obtain ⟨a,v,w⟩ := together.mp z
    rw [project_eq v,project_eq w,d.diag,ite_eq_left rfl]
    have := charge_nonneg d pool se s x y;have := charge_nonneg d pool se s y x;grind
  | false =>
    have a := h.displacement e ro m z
    have b := h.displacement e ro k ((same_exchange (d:=d) (s:=s) (se:=se) (x:=y)).trans z)
    have t := d.tri (project d se s o x) x (project d se s o y)
    have u := d.tri x y (project d se s o y)
    have r := d.symm x (project d se s o x)
    rw [ite_eq_right (by decide)];grind

structure Pairing (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) : Prop where
  data : Basis pool se
  root : o ∈ pool
  fine : Station d se s
  coarse : Station d se t
  after : Later se s t

def contacts (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (a : Ball V) :=
  (cell d pool se t a).filter fun x => decide (project d se s o x=x)

theorem contact_iff : x ∈ contacts d pool se s t o a ↔
    x ∈ cell d pool se t a ∧ project d se s o x=x := by simp [contacts]

theorem Pairing.center (h : Pairing d pool se s t o) (m : a ∈ labelList se t) :
    Geo.center d se t o a ∈ contacts d pool se s t o a := by
  have k := h.coarse.ok.centered h.data h.coarse.separate h.root m
  exact contact_iff.mpr ⟨k,h.after.fixed_center h.fine.ok h.fine.separate h.data h.coarse.separate a m o⟩

theorem Pairing.house (h : Pairing d pool se s t o) (m : x ∈ pool) :
    Geo.house d se t (project d se s o x)=Geo.house d se t x := by
  cases z : Geo.house d se s x with
  | none => rw [project,z];rfl
  | some a =>
    have q := (h.fine.projects h.data h.root m).2.1.trans z
    have own := h.fine.ok.label z
    obtain ⟨k,eq⟩ := label_iff.mp own
    have v := h.after.houses h.data h.coarse.separate k
      (v:=project d se s o x) (by rw [eq];exact q)
    rw [v,h.after.houses h.data h.coarse.separate k (v:=x) (by rw [eq];exact z)]

theorem Pairing.image (h : Pairing d pool se s t o) (m : x ∈ cell d pool se t a) :
    project d se s o x ∈ contacts d pool se s t o a := by
  obtain ⟨p,u⟩ := cell_iff.mp m
  have q := h.fine.projects h.data h.root p
  exact contact_iff.mpr ⟨cell_iff.mpr ⟨q.1,(h.house p).trans u⟩,q.2.2⟩

def retract (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V)
    (a : Ball V) (x : V) :=
  if house d se t x=some a then project d se s o x else center d se t o a

theorem Pairing.retracts (h : Pairing d pool se s t o) (p : a ∈ labelList se t)
    (m : x ∈ pool) : retract d se s t o a x ∈ contacts d pool se s t o a := by
  rw [retract];split
  · exact h.image (cell_iff.mpr ⟨m,by assumption⟩)
  · exact h.center p

theorem retract_fixed (m : x ∈ contacts d pool se s t o a) :
    retract d se s t o a x=x := by
  have ⟨p,e⟩ := contact_iff.mp m
  rw [retract,ite_eq_left (cell_iff.mp p).2,e]

end OnlineRTSP.Geo
