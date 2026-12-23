import Candidate.ScaledBalls
namespace OnlineRTSP.Dilation
open Network Geo
variable {V : Type} [DecidableEq V] {d d' : Network.Space V} {se : List (Geo.Ball V)}
    {s t : Geo.Stage V} {a b c : Geo.Ball V} {pool L : List V}
    {o x y : V} {k u v w K : Rat}


theorem later_map (p : 0<k) (w : Later se s t) :
    Later (se.map (expand k)) (shift k s) (shift k t) := by
  have nn := Rat.le_of_lt p
  refine ⟨w.time,?_,?_,?_,?_⟩
  · intro v g u b e
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp g
    obtain ⟨c,n,rfl⟩ := List.mem_map.mp b
    rw [shifted p,shifted p,expand_eq p] at e ⊢
    exact w.carry _ m _ n e
  · intro v g e
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp g
    rw [shifted p,expand_eq p] at e ⊢
    exact w.roots _ m e
  · intro v g
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp g
    rw [speed_scaled p,speed_scaled p]
    exact Rat.mul_le_mul_of_nonneg_left (w.rate _ m) nn
  · intro v g
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp g
    have u := Rat.mul_le_mul_of_nonneg_left (w.travel _ m) nn
    rw [raised p,raised p,speed_scaled p]
    change k*s.rad a+(t.time-s.time)*(k*speed se s a)≤k*t.rad a
    grind

theorem station_map (h : Factor k d d') (w : Geo.Station d se s) :
    Geo.Station d' (se.map (expand k)) (shift k s) := by
  have v := later_map h.positive w.birth
  rw [raised_start h.positive] at v
  refine ⟨valid_map h w.ok,v,?_⟩
  intro a e b f n
  obtain ⟨a0,i,rfl⟩ := List.mem_map.mp e
  obtain ⟨b0,j,rfl⟩ := List.mem_map.mp f
  rw [shifted h.positive,shifted h.positive,Ne,expand_eq h.positive] at n
  have v := Rat.mul_lt_mul_of_pos_left (w.separate a0 i b0 j n) h.positive
  rw [raised h.positive,raised h.positive,h.edge,←Rat.mul_add]
  exact v

theorem Factor.assembly (h : Factor k d d') (w : Pairing d pool se s t o) :
    Pairing d' pool (se.map (expand k)) (shift k s) (shift k t) o :=
  ⟨basis_map h.positive w.data,w.root,station_map h w.fine,station_map h w.coarse,
    later_map h.positive w.after⟩

omit [DecidableEq V] in
theorem Factor.owner (h : Factor k d d') (se : List (Ball V)) (s : Stage V) (x : V) :
    house d' (se.map (expand k)) (shift k s) x=(house d se s x).map (expand k) := by
  induction se with
  | nil => rfl
  | cons a z ih =>
    have eq : decide (d'.d (expand k a).1 x≤(shift k s).rad (expand k a))=
        decide (d.d a.1 x≤s.rad a) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq,h.edge,raised h.positive,cancel_pos h.positive];rfl
    rw [house,List.map_cons,List.find?,eq,house,List.find?]
    cases m : decide (d.d a.1 x≤s.rad a)
    · exact ih
    · change some ((shift k s).rep (expand k a))=some (expand k (s.rep a))
      rw [shifted h.positive]

omit [DecidableEq V] in
theorem Factor.named (h : Factor k d d') (se : List (Ball V)) (s : Stage V) (x : V) (a : Ball V) :
    house d' (se.map (expand k)) (shift k s) x=some (expand k a) ↔ house d se s x=some a := by
  rw [h.owner]
  cases house d se s x with
  | none => simp
  | some b => simp only [Option.map_some,Option.some.injEq,expand_eq h.positive]

theorem Factor.cell_eq (h : Factor k d d') (pool : List V) (se : List (Ball V))
    (s : Stage V) (a : Ball V) :
    cell d' pool (se.map (expand k)) (shift k s) (expand k a)=cell d pool se s a := by
  unfold cell
  apply List.filter_congr
  intro x _
  simp only [h.named]

theorem Factor.center_eq (h : Factor k d d') (se : List (Ball V)) (s : Stage V)
    (o : V) (a : Ball V) :
    center d' (se.map (expand k)) (shift k s) o (expand k a)=center d se s o a := by
  rw [center,center];simp only [h.named];rfl

theorem Factor.project_eq (h : Factor k d d') (se : List (Ball V)) (s : Stage V) (o x : V) :
    Geo.project d' (se.map (expand k)) (shift k s) o x=Geo.project d se s o x := by
  rw [Geo.project,Geo.project,h.owner]
  cases house d se s x with
  | none => rfl
  | some a => exact h.center_eq ..

theorem Factor.same (h : Factor k d d') (se : List (Ball V)) (s : Stage V) (x y : V) :
    sameCell d' (se.map (expand k)) (shift k s) x y=sameCell d se s x y := by
  rw [sameCell,sameCell,h.owner,h.owner]
  cases house d se s x <;> cases house d se s y <;>
    simp only [Option.map_none,Option.map_some,Option.isSome_none,Option.isSome_some,
      Bool.false_and,Bool.true_and,Option.some.injEq,expand_eq h.positive] <;> rfl

theorem Factor.spine (h : Factor k d d') (pool : List V) (se : List (Ball V))
    (s : Stage V) (o : V) :
    backbone d' pool (se.map (expand k)) (shift k s) o=backbone d pool se s o := by
  simp only [backbone,h.project_eq]

theorem Factor.portals (h : Factor k d d') (pool : List V) (se : List (Ball V))
    (s t : Stage V) (o : V) (a : Ball V) :
    contacts d' pool (se.map (expand k)) (shift k s) (shift k t) o (expand k a)=
      contacts d pool se s t o a := by
  simp only [contacts,h.cell_eq,h.project_eq]

end OnlineRTSP.Dilation

