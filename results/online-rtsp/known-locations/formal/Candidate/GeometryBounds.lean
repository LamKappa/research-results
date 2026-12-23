import Candidate.Cells
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {v z o : V}

omit [DecidableEq V] in
theorem isolate {X : Type} [DecidableEq X] {xs : List X} {a : X} (m : a ∈ xs)
    (nd : xs.Nodup) (f : X → Rat) :
    sumOn xs (fun i => if a=i then f i else 0)=f a := by
  have p : ∀ i ∈ xs.erase a, (if a=i then f i else 0)=(0:Rat) := by
    intro i v
    rw [ite_eq_right (Ne.symm (nd.mem_erase_iff.mp v).1)]
  rw [Join.pop_sum m,sumOn_congr _ p,all_zero,ite_eq_left rfl,Rat.add_zero]

theorem Valid.total (h : Valid d se s) (e : Basis pool se) :
    sumOn (labelList se s) (area se s)=mass se := by
  unfold area mass
  rw [commute]
  apply sumOn_congr;intro i m
  have r : s.rep i ∈ labelList se s := label_iff.mpr ⟨h.member _ m,h.fixed _ m⟩
  exact isolate r (e.simple.filter _) (fun _ => i.2)

def diamSum (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) :=
  sumOn (labelList se s) (fun a => diameter d (cell d pool se s a))

theorem Valid.width_bound (h : Valid d se s) (e : Basis pool se) :
    diamSum d pool se s ≤ (2*s.time-1)*mass se := by
  have p := sumOn_mono _ (fun _ m => h.radius e m)
  rw [sum_left,h.total e] at p
  exact p

theorem Valid.center_in (h : Valid d se s) (e : Basis pool se) (sep : Separate d se s)
    (ro : o ∈ pool) (hit : a ∈ labelList se s) :
    center d se s o a ∈ backbone d pool se s o := by
  have ⟨m,p⟩ := cell_iff.mp (h.centered e sep ro hit)
  exact back_iff.mpr ⟨m,project_eq p _⟩

theorem Valid.backbone_sparse (_h : Valid d se s) (e : Basis pool se) (sep : Separate d se s)
    (big : 6 ≤ s.time) (lo : Later se (start V) s) (o : V) :
    Sparse d (backbone d pool se s o) se := by
  intro b m x px y py bx by'
  have growth := lo.travel b m
  have pos := e.positive _ m
  have bound : 5*b.2 ≤ s.rad b := by
    have u := Rat.mul_le_mul_of_nonneg_left (e.lower (start V) m) (by grind : 0 ≤ s.time-1)
    have t := Rat.mul_le_mul_of_nonneg_right big (Rat.le_of_lt pos)
    have e0 : (start V).rad b=0 := rfl
    have e1 : (start V).time=1 := rfl
    rw [e0,e1] at growth;grind
  have p := project_eq (sep.owns m (Rat.le_trans bx bound)) o
  have q := project_eq (sep.owns m (Rat.le_trans by' bound)) o
  exact (back_iff.mp px).2.symm.trans (p.trans (q.symm.trans (back_iff.mp py).2))

theorem separated_distance (e : Basis pool se) (h : Valid d se s)
    (base : Separate d se s) (coarse : Separate d se t)
    (later : Later se s t) (v0 : v ∈ pool) (home : o ∈ pool)
    (diff : sameCell d se t v z=false)
    {k : Rat} (kpos : 1<k) (late : k*s.time ≤ t.time) :
    d.d v (project d se s o v) ≤ 2/(k-1)*d.d v z := by
  have price := d.pos v z
  have positive : 0<k-1 := by grind
  have coin : 0 ≤ 2/(k-1) := by
    apply Rat.le_of_mul_le_mul_right _ positive
    rw [Rat.div_mul_cancel (Rat.ne_of_gt positive)];grind
  cases own : house d se s v with
  | none =>
    have eq : project d se s o v=v := by rw [project,own];rfl
    rw [eq,d.diag];exact Rat.mul_nonneg coin price
  | some r =>
    obtain ⟨a,m,p,q⟩ := housed own
    have hit := h.label own
    have inC := h.centered e base home hit
    have le := diameter_bound d (cell_iff.mpr ⟨v0,own⟩) inC
    have ge := h.radius e hit
    have bound : d.d v (center d se s o r) ≤ (2*s.time-1)*speed se s a := by
      rw [speed,q];exact Rat.le_trans le ge
    have out : t.rad a < d.d a.1 z := by
      by_cases y : d.d a.1 z ≤ t.rad a
      · have kept := coarse.owns m (Rat.le_trans p (later.rad e m))
        have x := together.mpr ⟨_,kept,coarse.owns m y⟩
        rw [diff] at x;contradiction
      · exact Rat.not_le.mp y
    have rate := later.travel _ m
    have dist := d.tri a.1 v z
    have zl := Rat.le_of_lt (e.speed_pos s m)
    have a1 := Rat.mul_le_mul_of_nonneg_right late zl
    have a2 := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt positive)
    have a3 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt kpos) zl
    rw [project_eq own]
    apply Rat.le_of_mul_le_mul_right _ positive
    rw [Rat.mul_assoc,Rat.mul_comm (d.d v z),←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt positive)]
    grind

end OnlineRTSP.Geo
