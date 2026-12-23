import Candidate.EventDrop
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {v z o : V}

def house (d : Space V) (se : List (Ball V)) (s : Stage V) (v : V) :=
  (se.find? (fun a => decide (d.d a.1 v ≤ s.rad a))).map s.rep

def cell (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (a : Ball V) :=
  pool.filter fun v => decide (house d se s v=some a)

def center (d : Space V) (se : List (Ball V)) (s : Stage V) (o : V) (a : Ball V) :=
  if house d se s o=some a then o else a.1

def project (d : Space V) (se : List (Ball V)) (s : Stage V) (o v : V) :=
  ((house d se s v).map (center d se s o)).getD v

def backbone (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (o : V) :=
  pool.filter fun v => decide (project d se s o v=v)

def sameCell (d : Space V) (se : List (Ball V)) (s : Stage V) (v z : V) :=
  (house d se s v).isSome && decide (house d se s v=house d se s z)

omit [DecidableEq V] in
theorem housed (h : house d se s v=some a) :
    ∃ i ∈ se, d.d i.1 v ≤ s.rad i ∧ s.rep i=a := by
  obtain ⟨i,k,eq⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i,List.mem_of_find?_eq_some k,(by have test := List.find?_some k;exact of_decide_eq_true test),eq⟩

theorem Separate.owns (sep : Separate d se s) (m : a ∈ se) (p : d.d a.1 v ≤ s.rad a) :
    house d se s v=some (s.rep a) := by
  unfold house
  cases k : se.find? (fun i => decide (d.d i.1 v ≤ s.rad i)) with
  | none => exact False.elim (List.find?_eq_none.mp k a m (decide_eq_true p))
  | some i =>
    have h : d.d i.1 v ≤ s.rad i := (by have test := List.find?_some k;exact of_decide_eq_true test)
    have mem := List.mem_of_find?_eq_some k
    have eq : s.rep i=s.rep a := by
      by_cases e : s.rep i=s.rep a
      · exact e
      have := sep _ mem _ m e
      have := d.tri i.1 v a.1
      have := d.symm a.1 v
      grind
    exact congrArg some eq

theorem cell_iff :
    v ∈ cell d pool se s a ↔ v ∈ pool ∧ house d se s v=some a := by simp [cell]
theorem label_iff : a ∈ labelList se s ↔ a ∈ se ∧ s.rep a=a := by simp [labelList,active]
theorem back_iff : v ∈ backbone d pool se s o ↔ v ∈ pool ∧ project d se s o v=v := by
  simp [backbone]
theorem together : sameCell d se s v z=true ↔
    ∃ b, house d se s v=some b ∧ house d se s z=some b := by
  unfold sameCell
  cases house d se s v <;> cases house d se s z <;> simp <;> grind

theorem Valid.label (h : Valid d se s) (p : house d se s v=some a) : a ∈ labelList se s := by
  obtain ⟨i,m,_,rfl⟩ := housed p
  exact label_iff.mpr ⟨h.member _ m,h.fixed _ m⟩

theorem Valid.centered (h : Valid d se s) (e : Basis pool se) (sep : Separate d se s)
    (root : o ∈ pool) (r : a ∈ labelList se s) :
    center d se s o a ∈ cell d pool se s a := by
  obtain ⟨m,eq⟩ := label_iff.mp r
  rw [center]
  split
  · exact cell_iff.mpr ⟨root,by assumption⟩
  · have z := sep.owns m (v:=a.1) (by rw [d.diag];exact h.nonneg _ m)
    rw [eq] at z
    exact cell_iff.mpr ⟨e.ground _ m,z⟩

theorem project_eq (h : house d se s v=some a) (o : V) :
    project d se s o v=center d se s o a := by rw [project,h];rfl

theorem atRoot (d : Space V) (se : List (Ball V)) (s : Stage V) (o : V) :
    project d se s o o=o := by
  cases e : house d se s o with
  | none => rw [project,e];rfl
  | some a => rw [project_eq e,center,ite_eq_left e]

theorem Valid.radius (h : Valid d se s) (e : Basis pool se)
    (hit : a ∈ labelList se s) :
    diameter d (cell d pool se s a) ≤ (2*s.time-1)*area se s a := by
  have ⟨m,eq⟩ := label_iff.mp hit
  have pos := e.speed_pos s m
  rw [speed,eq] at pos
  apply diameter_le d (Rat.mul_nonneg (by have := h.time;grind) (Rat.le_of_lt pos))
  intro x u y w
  obtain ⟨i,l,p,r⟩ := housed (cell_iff.mp u).2
  obtain ⟨j,k,q,t⟩ := housed (cell_iff.mp w).2
  have z := h.bound i l j k (r.trans t.symm)
  rw [speed,r] at z
  have := d.tri x i.1 y;have := d.tri i.1 j.1 y;have := d.symm i.1 x;grind

theorem Later.houses (h : Later se s t) (e : Basis pool se)
    (sep : Separate d se t) (r : a ∈ se) (a0 : house d se s v=some (s.rep a)) :
    house d se t v=some (t.rep a) := by
  obtain ⟨i,m,p,u⟩ := housed a0
  rw [sep.owns m (Rat.le_trans p (h.rad e m)),h.carry _ m _ r u]

theorem Later.internal (h : Later se s t) (e : Basis pool se) (sep : Separate d se t)
    (inside : sameCell d se s v z=true) : sameCell d se t v z=true := by
  obtain ⟨a,p,q⟩ := together.mp inside
  obtain ⟨i,m,r,f⟩ := housed p
  exact together.mpr ⟨_,sep.owns m (Rat.le_trans r (h.rad e m)),h.houses e sep m
    (q.trans (congrArg some f.symm))⟩

theorem Later.fixed_center (h : Later se s t) (ok : Valid d se s) (sep : Separate d se s)
    (e : Basis pool se) (last : Separate d se t)
    (a : Ball V) (m : a ∈ labelList se t) (o : V) :
    project d se s o (center d se t o a)=center d se t o a := by
  obtain ⟨p,q⟩ := label_iff.mp m
  rw [center];split
  · exact atRoot ..
  · rename_i no
    have eq := h.roots a p q
    have active := sep.owns p (v:=a.1) (by rw [d.diag];exact ok.nonneg _ p)
    rw [eq] at active
    rw [project_eq active,center]
    split
    · rename_i before
      have z := h.houses e last p (v:=o) (by rw [eq];exact before)
      rw [q] at z;contradiction
    · rfl

end OnlineRTSP.Geo
