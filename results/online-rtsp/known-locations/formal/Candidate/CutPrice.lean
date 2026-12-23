import Candidate.TourCuts
namespace OnlineRTSP.Price
open Network Join Polytope

variable {V : Type} [DecidableEq V] {pool vs : List V} {x : Edge V → Rat}

theorem cut_iff (all : ∀ i, i ∈ pool) (dist : vs.Nodup) :
    valid (complete vs) (boxed (complete vs) 2 (planes pool vs)) x ↔
      CutPoint vs (complete vs) x ∧ ∀ i ∈ complete vs, x i ≤ 2 := by
  rw [rectangular (simple_edges dist)]
  constructor
  · rintro ⟨bounds,c⟩
    refine ⟨⟨fun _ m => in_complete.mp m,fun i m => (bounds i m).1,?_⟩,fun i m => (bounds i m).2⟩
    intro s a b
    have eq := c (cutRow s) ((planes_spec _ _ all _).mpr ⟨s,⟨a,b⟩,rfl⟩)
    rw [cut_formula] at eq
    change _ ≤ ((-2:Int):Rat) at eq;grind
  · rintro ⟨cap,b⟩
    refine ⟨fun i m => ⟨cap.nonneg i m,b i m⟩,?_⟩
    intro a m
    obtain ⟨s,⟨u,w⟩,rfl⟩ := (planes_spec _ _ all _).mp m
    have q := cap.large s u w
    rw [cut_formula]
    change _ ≤ ((-2:Int):Rat)
    grind

omit [DecidableEq V] in
theorem saturated (vs : List V) :
    CutPoint vs (complete vs) (fun _ => 2) := by
  refine ⟨fun _ m => in_complete.mp m,fun _ _ => by grind,?_⟩
  rintro c ⟨i,a,s⟩ ⟨j,b,t⟩
  rw [←capacity_same]
  exact mask_element (v:= (i,j)) (fun _ _ => by grind)
    (in_complete.mpr ⟨a,b⟩) (by simp [cross,undirected,s,t])

def clampTwo (x : Edge V → Rat) : Edge V → Rat := fun e => min 2 (x e)

omit [DecidableEq V] in
theorem bounded_two {l : Graph V} (q : CutPoint vs l x) :
    CutPoint vs l (clampTwo x) ∧ ∀ e ∈ l, clampTwo x e ≤ 2 := by
  classical
  have n (e) (m : e ∈ l) : 0 ≤ clampTwo x e := by
    have := q.nonneg e m;unfold clampTwo;grind
  refine ⟨⟨q.on,n,?_⟩,fun _ _ => by unfold clampTwo;grind⟩
  intro c a b
  rw [←capacity_same]
  let gate := cross (undirected V) c
  by_cases h : ∃ i ∈ l, gate i=true ∧ 2 ≤ x i
  · obtain ⟨i,m,w,z⟩ := h
    have e := mask_element n m w
    rw [show clampTwo x i=2 by unfold clampTwo;grind] at e
    exact e
  · have d := q.large c a b
    rw [←capacity_same] at d
    apply Rat.le_trans d
    apply sumOn_mono
    intro i m
    change chooseOn gate x i ≤ chooseOn gate (clampTwo x) i
    by_cases e : gate i=true
    · have lo : ¬2 ≤ x i := fun v => h ⟨i,m,e,v⟩
      unfold chooseOn clampTwo;grind
    · unfold chooseOn;grind

def mu (pool vs : List V) (d : Space V) : Rat :=
  match vs with
  | [] => 0
  | root::_ =>
    let l := complete vs
    let w := Flow.scaled l (fare d)
    implicitValue (complete pool) (root,root) l 2 1 (minCutRule pool vs) w /
      ((Flow.common (fare d) l):Rat)

omit [DecidableEq V] in
theorem real_price (d : Space V) (l : Graph V) (x : Edge V → Rat) :
    result l (Flow.scaled l (fare d)) x=(Flow.common (fare d) l:Rat)*pay l x (fare d) := by
  rw [result,dot,pay,←sum_left]
  apply sumOn_congr
  intro i m
  rw [Flow.integral_capacity (f:=fare d) (fun _ _ => d.pos ..) i m]
  grind

/-- Exact optimum of the full two-edge-cut relaxation. The list of all
    cuts occurs in the correctness argument only. The solver queries a
    minimum cut of the current rational vector at every separation step. -/
theorem price_exact (all : ∀ i, i ∈ pool) (nd : vs.Nodup) (d : Space V) :
    (∃ y, CutPoint vs (complete vs) y ∧ (∀ e ∈ complete vs, y e ≤ 2) ∧
      pay (complete vs) y (fare d)=mu pool vs d) ∧
      ∀ x, CutPoint vs (complete vs) x → mu pool vs d ≤ pay (complete vs) x (fare d) := by
  cases vs with
  | nil =>
    exact ⟨⟨_,saturated [],by simp [complete],rfl⟩,fun _ _ => Rat.le_refl⟩
  | cons r l =>
    let xs := r::l
    let L := complete xs
    let W := Flow.scaled L (fare d)
    have member : (r,r) ∈ L := in_complete.mpr ⟨.head _,.head _⟩
    have valid := (cut_iff all nd).mpr ⟨saturated _,fun _ _ => Rat.le_refl⟩
    obtain ⟨⟨y,ry,eq⟩,low⟩ := rule_optimum (complete pool) (r,r) (Stored.all_edges pool all)
      (simple_edges nd) member (separates _ _ all nd) (planes_modest _ _) (by decide)
      ⟨_,valid⟩ W
    let D := ((Flow.common (fare d) L):Rat)
    have p : 0 < D := Rat.natCast_pos.mpr (Flow.common_positive _ _)
    have equality : mu pool xs d=pay L y (fare d) := by
      change implicitValue (complete pool) (r,r) L 2 1 (minCutRule pool xs) W/D=_
      rw [←eq]
      change result L (Flow.scaled L (fare d)) y/D=_
      rw [real_price,Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt p)]
    have q := (cut_iff all nd).mp ry
    refine ⟨⟨y,q.1,q.2,equality.symm⟩,?_⟩
    intro u feasible
    have h := low _ ((cut_iff all nd).mpr (bounded_two feasible))
    rw [←eq] at h
    unfold W at h
    change result L (Flow.scaled L (fare d)) y ≤ result L (Flow.scaled L (fare d)) (clampTwo u) at h
    rw [real_price,real_price] at h
    rw [equality]
    refine Rat.le_trans (Rat.le_of_mul_le_mul_left h p) ?_
    apply sumOn_mono
    intro i _
    exact Rat.mul_le_mul_of_nonneg_right (by unfold clampTwo;grind) (d.pos ..)

end OnlineRTSP.Price
