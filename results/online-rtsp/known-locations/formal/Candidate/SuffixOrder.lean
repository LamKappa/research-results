import Candidate.SuffixCharge
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}

variable {whole march targets line : List V}


theorem scale_cap : tiny + 4*theta + 5*tau ≤ 8*tau := by decide +kernel

structure Source (d : Space V) (o : V) (pool : List V) (whole : List V)
    (x : V) (l : List V) : Prop where
  full : ∀ v, v ∈ pool
  closed : completeWalk pool o whole
  tail : (moves x l).Sublist (moves o whole)
  bottom : endpoint x l=o
  nonneg : 0 ≤ length d o whole

structure Destination (d : Space V) (o : V) (pool : List V)
    (se : List (Ball V)) (t : Stage V) (x : V) (l march targets line : List V) : Prop where
  endAt : endpoint o march=project d se t o x
  root : o ∈ targets
  keep : ∀ y ∈ targets, y ∈ o::march ∨ ∃ z ∈ x::l, project d se t o z=y
  distinct : targets.Nodup
  included : targets ⊆ pool
  cheap : Near d targets o line

theorem Geometry.suffix_walk (h : Geometry d pool o se s t K)
    (src : Source d o pool whole x l)
    (dst : Destination d o pool se t x l march targets line) :
    via d o o line ≤ length d o march + areaX d se t (moves x l) +
      Geo.crossing d se s t o (moves x l)+2*linkSum d pool se s t o+tau*length d o whole := by
  obtain ⟨_,p,e⟩ := h.outer_order dst.distinct (src.full x) (fun _ _ => src.full _)
    src.bottom dst.endAt dst.root dst.keep
  have cover : targets ⊆ o::whole := fun _ m => src.closed.1 (dst.included m)
  obtain ⟨_,w,q⟩ := shortcut_price d dst.root dst.distinct cover src.closed.2.2
  have z := outside_total d se s t o (moves x l)
  exact dst.cheap.apply_two p (Rat.le_trans e (by grind)) w q

theorem Geometry.suffix (h : Geometry d pool o se s t K)
    (src : Source d o pool whole x l)
    (dst : Destination d o pool se t x l march targets line)
    {work : Ball V → Rat} (due : Due d pool se s t o x (moves x l) work) :
    sumOn (labelList se t) work + via d o o line ≤
      length d x l + length d o march + 8*tau*length d o whole := by
  have outer := h.suffix_walk src dst
  have inner := h.sum_due (src.full x) due
  have cc := h.crossing src.closed
  have k := h.link o whole src.closed.1 src.closed.2.1
  have z := h.diameter o whole src.closed.1 src.closed.2.1
  have both := Rat.mul_le_mul_of_nonneg_right scale_cap src.nonneg
  have sub : Geo.crossing d se s t o (moves x l) ≤ Geo.crossing d se s t o (moves o whole) :=
    sub_cost _ (fun p => by
      have := d.pos p.1 (project d se s o p.1)
      have := d.pos p.2 (project d se s o p.2)
      rw [extra];split <;> grind) src.tail
  unfold length at *
  grind

theorem Geometry.at_release (h : Geometry d pool o se s t K)
    (src : Source d o pool whole x l)
    (dst : Destination d o pool se t x l march targets line)
    {work : Ball V → Rat} (due : Due d pool se s t o x (moves x l) work)
    {C paid date : Rat} (late : paid+length d o march ≤ date)
    (run : date+length d x l ≤ C) (truth : length d o whole ≤ C) :
    sumOn (labelList se t) work + via d o o line ≤ C-paid+8*tau*C := by
  have b := h.suffix src dst due
  have q := Rat.mul_le_mul_of_nonneg_left truth (by have := tau_pos;grind : 0 ≤ 8*tau)
  grind

end OnlineRTSP.Geo
