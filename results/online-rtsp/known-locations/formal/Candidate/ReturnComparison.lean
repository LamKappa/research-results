import Candidate.ObserveAt
import Candidate.OpenProjection
namespace OnlineRTSP.Geo
open Network 
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}


/-- The price of the external march needed after the handover. -/
def backCost (L S : Rat) := max (S/2) (S-L)

structure HomeLine (d : Space V) (pool : List V) (o u : V)
    (targets line : List V) (L : Rat) : Prop where
  root : o∈targets
  distinct : targets.Nodup
  cheap : Near d targets o line
  front : d.d o u≤L

structure ReturnAt (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o u : V) (targets march : List V) (x : V) (l : List V) : Prop where
  atCut : endpoint u march=project d se t o x
  covers : ∀ y ∈ targets, y=o ∨ y∈u::march ∨ ∃ z∈x::l, project d se t o z=y

theorem HomeLine.connect (h : HomeLine d pool o u targets line L)
    (all : ∀ x, x∈pool) (closed : completeWalk pool o whole)
    (last : endpoint u path=o) (keep : targets⊆o::u::path) :
    backCost L (via d o o line) ≤ length d u path+tau*length d o whole := by
  have d0 := Network.direct d u path
  rw [last,d.symm] at d0
  have limit := h.front
  have prev : targets ⊆ o::whole := fun x _ => closed.1 (all x)
  obtain ⟨loop,r,w⟩ := shortcut_price d h.root h.distinct prev closed.2.2
  have done : endpoint o (u::path)=o := last
  obtain ⟨v,a,b⟩ := shortcut_price d h.root h.distinct keep done
  have cap := h.cheap.apply_two a b r w
  have nn := Rat.mul_nonneg (Rat.le_of_lt tau_pos)
    (show 0≤length d o whole from nn_sum (fun _ _ => d.pos ..))
  rw [next_length] at cap
  unfold backCost;grind

omit [DecidableEq V] in
theorem last_used (x : V) (l : List V) : endpoint x l∈x::l := by
  induction l generalizing x with
  | nil => exact .head _
  | cons u l ih => exact .tail _ (ih u)

theorem Geometry.homeward (h : Geometry d pool o se s t K)
    (src : Source d o pool whole x l) (dst : HomeLine d pool o u targets line L)
    (m : ReturnAt d se t o u targets march x l) :
    backCost L (via d o o line) ≤
      length d u march+areaX d se t (moves x l)+Geo.crossing d se s t o (moves x l)+
        2*linkSum d pool se s t o+tau*length d o whole := by
  obtain ⟨p,endAt,_,passed,price⟩ := h.open_piece src.full src.bottom
    (src.full _) (src.full _)
  rw [atRoot] at endAt
  have ret : endpoint u (march++p)=o := by rw [endpoint_join,m.atCut,endAt]
  have visit : targets ⊆ o::u::(march++p) := by
    intro v j
    rcases m.covers _ j with rfl|w|⟨z,b,rfl⟩
    · exact .head _
    · exact .tail _ (show v∈(u::march)++p from List.mem_append_left p w)
    · have q := passed z b (src.full _)
      rcases List.mem_cons.mp q with e|e
      · rw [e,←m.atCut]
        exact .tail _ (show endpoint u march∈(u::march)++p from List.mem_append_left p (last_used u march))
      · exact .tail _ (.tail _ (List.mem_append_right _ e))
  have k := dst.connect src.full src.closed ret visit
  rw [length_join,m.atCut] at k
  have z := outside_total d se s t o (moves x l)
  grind

theorem Geometry.return_charge (h : Geometry d pool o se s t K)
    (src : Source d o pool whole x l) (dst : HomeLine d pool o u targets line L)
    (m : ReturnAt d se t o u targets march x l)
    (due : Due d pool se s t o x (moves x l) work) :
    sumOn (labelList se t) work + backCost L (via d o o line) ≤
      length d x l + length d u march + 8*tau*length d o whole := by
  have outer := h.homeward src dst m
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
  unfold length at *;grind

end OnlineRTSP.Geo

