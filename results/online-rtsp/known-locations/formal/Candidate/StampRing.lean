import Candidate.CircleShare
namespace OnlineRTSP.Circle
open Network
variable {V : Type} {d : Space V} {o v u : V} {l vs : List V} {R h x y p q t s : Rat}
    {a b : List (V × Rat)} {z : V × Rat}


def forward (d : Space V) (x y : V × Rat) := x.2+d.d x.1 y.1 ≤ y.2

def stamps (d : Space V) (v : V) (t : Rat) : List V → List (V × Rat)
  | [] => []
  | x::l =>
    let t' := t+d.d v x
    (x,t')::stamps d x t' l

theorem stamps_map (d : Space V) (v : V) (t : Rat) (l : List V) :
    (stamps d v t l).map Prod.fst=l := by
  induction l generalizing v t with
  | nil => rfl
  | cons x l ih => simp only [stamps,List.map_cons,ih]

theorem stamp_bounds (o : V) (m : z ∈ stamps d v t l) :
    forward d (v,t) z ∧ z.2+d.d z.1 o ≤ t+via d v o l := by
  induction l generalizing v t with
  | nil => contradiction
  | cons x l ih =>
    rw [stamps] at m;rw [via_step]
    rcases List.mem_cons.mp m with eq|m
    · rw [eq]
      refine ⟨Rat.le_refl,?_⟩
      have a := Network.direct d x (l++[o])
      rw [Route.via_endpoint] at a
      change d.d x o ≤ via d x o l at a
      dsimp only;grind
    · obtain ⟨e,b⟩ := ih m
      have := d.tri v x z.1;unfold forward at e ⊢;dsimp only at e ⊢;grind

theorem stamps_good (d : Space V) (v : V) (t : Rat) (l : List V) :
    (stamps d v t l).Pairwise (forward d) := by
  induction l generalizing v t with
  | nil => exact .nil
  | cons x l ih =>
    rw [stamps];exact .cons (fun _ m => (stamp_bounds x m).1) (ih ..)

def first (d : Space V) (o : V) (l : List V) := stamps d o 0 l
def second (d : Space V) (o : V) (l : List V) := stamps d o (via d o o l) l

theorem travels (d : Space V) (o : V) (l : List V) :
    (first d o l++second d o l).Pairwise (forward d) := by
  apply List.pairwise_append.mpr
  refine ⟨stamps_good ..,stamps_good ..,?_⟩
  intro a m b n
  have x := (stamp_bounds o m).2
  have y := (stamp_bounds o n).1
  have := d.tri a.1 o b.1
  unfold forward at y ⊢
  change a.2+d.d a.1 o ≤ 0+via d o o l at x
  change via d o o l+d.d o b.1 ≤ b.2 at y
  grind

theorem upper_of_stamp (m : z ∈ first d o l) : 0 ≤ z.2 ∧ z.2 ≤ via d o o l := by
  obtain ⟨t,s⟩ := stamp_bounds o m
  have := d.pos o z.1;have := d.pos z.1 o
  change 0+d.d o z.1 ≤ z.2 at t;grind

def shift (R : Rat) (v : V × Rat) := (v.1,v.2+R)

theorem shift_stamps (d : Space V) (v : V) (t R : Rat) (l : List V) :
    stamps d v (t+R) l=(stamps d v t l).map (shift R) := by
  induction l generalizing v t with
  | nil => rfl
  | cons x l ih =>
    simp only [stamps,List.map_cons,shift]
    rw [show t+R+d.d v x=t+d.d v x+R by grind,ih]

theorem repeat_loop (d : Space V) (o : V) (l : List V) :
    second d o l=(first d o l).map (shift (via d o o l)) := by
  unfold first second;rw [←shift_stamps,Rat.zero_add]

end OnlineRTSP.Circle
