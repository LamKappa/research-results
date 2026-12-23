import Candidate.EventGrid
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {m k : Nat}

theorem FixedGrid.delay_scale (f : FixedGrid m d pool se endTime) (h : StateGrid k se s)
    (e : Basis pool se) :
    ∃ j : Nat, 0<j ∧ digits j ≤ digits m+width (2*mass se) ∧
      Grid (k*m*j) (delay d pool se s endTime) := by
  have last : Grid (k*m) (endTime-s.time) :=
    (show Grid (k*m) endTime by rw [Nat.mul_comm];exact f.endAt.refine k).sub (h.time.refine m)
  have any {z : Rat} (g : Grid (k*m) z) :
      ∃ j : Nat, 0<j ∧ digits j ≤ digits m+width (2*mass se) ∧ Grid (k*m*j) z :=
    ⟨1,by decide,by have := digits_pos m;change 1 ≤ _;omega,g.refine _⟩
  have dist (x) (a : x ∈ pool) (y) (b : y ∈ pool) : Grid (k*m) (d.d x y) := by
    rw [Nat.mul_comm];exact (f.distance x a y b).refine k
  rcases delay_cases d pool se s endTime with stop|⟨p,u,t⟩|⟨p,u,t⟩
  · rw [stop];exact any last
  · obtain ⟨x,y⟩ := cart_mem.mp u
    rw [←t,delayPair]
    split
    · exact any last
    · rw [Rat.max_def];split
      · apply Grid.divide _ _ f.pos
        · have := e.speed_pos s x;have := e.speed_pos s y;grind
        · have := e.upper s p.1;have := e.upper s p.2;grind
        · exact ((dist _ (e.ground _ x) _ (e.ground _ y)).sub
            ((h.rad _ x).refine m)).sub ((h.rad _ y).refine m)
        · exact (f.price s _).add (f.price s _)
      · exact any (grid_zero _)
  · obtain ⟨x,y⟩ := cart_mem.mp u
    rw [←t,delayPoint];split
    · exact Grid.divide ((dist _ (e.ground _ x) _ y).sub ((h.rad _ x).refine m)) (f.price s _) f.pos
        (e.speed_pos s x) (by have := e.upper s p.1;have := e.mass_pos;grind)
    · exact any last

def advanceCost (m : Nat) (se : List (Ball V)) := 3*digits m+width (2*mass se)

theorem FixedGrid.next (f : FixedGrid m d pool se endTime) (h : StateGrid k se s)
    (e : Basis pool se) (v : Valid d se s) (le : s.time ≤ endTime) :
    ∃ z, StateGrid z se (tick d pool se s endTime) ∧ digits z ≤ digits k+advanceCost m se := by
  obtain ⟨j,p,cap,grid⟩ := f.delay_scale h e
  have u := tick_facts e v le
  refine ⟨k*m*j*m,⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h.pos f.pos) p) f.pos,?_,?_⟩,?_⟩
  · rw [u.2.2.1]
    exact (((h.time.refine m).refine j).add grid).refine _
  · intro a x;rw [u.2.2.2.2]
    exact ((((h.rad _ x).refine m).refine j).refine m).add (grid.product (f.price _ _))
  · have := digits_prod k m;have := digits_prod (k*m) j
    have := digits_prod (k*m*j) m;unfold advanceCost;omega

theorem FixedGrid.run (f : FixedGrid m d pool se endTime) (h : StateGrid m se s)
    (e : Basis pool se) (v : Valid d se s) (le : s.time ≤ endTime) (j : Nat) :
    ∃ z, StateGrid z se (atStep d pool se s endTime j) ∧ digits z ≤ digits m+j*advanceCost m se := by
  induction j with
  | zero => exact ⟨m,h,by rw [Nat.zero_mul,Nat.add_zero];omega⟩
  | succ j ih =>
    obtain ⟨z,g,p⟩ := ih
    obtain ⟨ok,_,u,_⟩ := stage_at e v le j
    obtain ⟨b,r,t⟩ := f.next g e ok u
    exact ⟨b,r,by rw [Nat.succ_mul];omega⟩

theorem Valid.radius_bound (h : Valid d se s) (e : Basis pool se) (le : s.time ≤ endTime)
    (m : a ∈ se) : s.rad a ≤ endTime*mass se := by
  have z := h.bound a m a m rfl
  rw [d.diag] at z
  have p := Rat.mul_le_mul_of_nonneg_left (e.upper s a)
    (by have := h.time;grind : 0 ≤ 2*s.time-1)
  have t := Rat.mul_le_mul_of_nonneg_right le e.mass_pos
  have := e.mass_pos
  grind

def precision (m : Nat) (se : List (Ball V)) (T : Rat) (k : Nat) :=
  width T+width (mass se)+2*(digits m+k*advanceCost m se)

theorem FixedGrid.precise (f : FixedGrid m d pool se endTime) (h : StateGrid m se s)
    (e : Basis pool se) (v : Valid d se s) (le : s.time ≤ endTime) (j : Nat) :
    let t := atStep d pool se s endTime j
    width t.time ≤ precision m se endTime j ∧
      ∀ a ∈ se, width (t.rad a) ≤ precision m se endTime j := by
  obtain ⟨z,g,b⟩ := f.run h e v le j
  obtain ⟨ok,_,up,_⟩ := stage_at e v le j
  have a := g.time.size g.pos (by have := ok.time;grind) up
  constructor
  · unfold precision;omega
  · intro i m
    have w := (g.rad i m).size g.pos (ok.nonneg _ m) (ok.radius_bound e up m)
    have c := width_mul endTime (mass se)
    unfold precision;omega

end OnlineRTSP.Geo
