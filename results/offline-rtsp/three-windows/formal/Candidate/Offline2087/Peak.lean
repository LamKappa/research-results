import Candidate.Offline2087.Island
import Candidate.Offline2087.Town
/-! Appendix F: charge a future recovery to the greatest actual need
in the chosen row's descendant set, with the same representative visits. -/
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

section Time
variable {l : List Slot} {s t : Slot} {x : Rat}

theorem lower (h : covers x l) (m : s∈l) : x≤s.clock := by
  induction l generalizing x with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨rfl,k,p⟩ := h
    rcases List.mem_cons.mp m with rfl|v
    · exact Rat.le_refl
    · have := ih p v;grind

theorem temporal (h : covers x l) (z : l.Pairwise (fun s t => s.number<t.number))
    (a : s∈l) (b : t∈l) (d : s.number≤t.number) : s.clock≤t.clock := by
  induction l generalizing x with
  | nil => contradiction
  | cons y l ih =>
    have k := lower h b
    obtain ⟨rfl,_,v⟩ := h
    obtain ⟨m,n⟩ := List.pairwise_cons.mp z
    rcases List.mem_cons.mp a with rfl|f
    · exact k
    · rcases List.mem_cons.mp b with rfl|q
      · have := m _ f;omega
      · exact ih v n f q
end Time

section Descend
variable {V : Type} [DecidableEq V] {a : Layers V} {u : Tape V} {i j : ArcId V}
omit [DecidableEq V] in
theorem source (p : a.Routed u) (n : j∈u) : a.available u j.1 (orient j).1 := by
  induction p with
  | nil => contradiction
  | @cons e l d valid fresh outside no due prev ih =>
    have t : a.available l j.1 (orient j).1 := by
      rcases List.mem_cons.mp n with rfl|k
      · exact prev
      · exact ih k
    rcases t with t|⟨x,m,c,p⟩
    · exact .inl t
    · exact .inr ⟨x,.tail _ m,c,p⟩

omit [DecidableEq V] in
theorem parent_unique (p : a.Routed u) (m : i∈u) (n : j∈u) (x : (orient i).2=(orient j).2) :
    i=j := by
  induction p with
  | nil => contradiction
  | @cons e l d valid fresh outside no due prev ih =>
    rcases List.mem_cons.mp m with rfl|q <;> rcases List.mem_cons.mp n with rfl|w
    · rfl
    · exact False.elim (fresh ⟨j,w,x.symm⟩)
    · exact False.elim (fresh ⟨i,q,x⟩)
    · exact ih q w

def Earlier (a : Layers V) :=
  ∀ s∈a.slots, ∀ t∈a.slots, s.number≤t.number → ∀ x, a.actual t x=true → a.actual s x=true

omit [DecidableEq V] in
theorem labels (p : a.Routed u) (h : Earlier a) (m : i∈u) (n : j∈u)
    (x : (orient i).2=(orient j).1) : j.1.number≤i.1.number := by
  rcases source p n with (ports|⟨s,v,y,c⟩)|⟨t,v,y,c⟩
  · rw [←x] at ports;exact False.elim ((p.details m).2.1 ports)
  · by_cases k : j.1.number≤i.1.number
    · exact k
    · have z := h _ (p.details m).1 _ v (by omega) _ c
      rw [←x,(p.details m).2.2.1] at z;contradiction
  · have e := parent_unique p m v (x.trans c.symm)
    rw [e];exact y

theorem subtree (p : a.Routed u) (h : Earlier a) (m : i∈u)
    {x : V} (r : below (u.map orient) (orient i).2 x=true) :
    ∃ j∈u, (orient j).2=x ∧ j.1.number≤i.1.number := by
  classical
  let P := fun v => ∃ j∈u, (orient j).2=v ∧ j.1.number≤i.1.number
  let S := fun x => decide (P x)
  have c : Split.closed S (u.map orient) := by
    intro e n t
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp n
    obtain ⟨k,v,y,d⟩ := (show P (orient j).1 from of_decide_eq_true t)
    exact decide_eq_true ⟨j,b,rfl,Nat.le_trans (labels p h v b y) d⟩
  have here : S (orient i).2=true := decide_eq_true ⟨i,m,rfl,Nat.le_refl _⟩
  exact of_decide_eq_true (close_down S here c r)
end Descend

variable {C V : Type} [DecidableEq C] [DecidableEq V] {b : Town C V}
    {q : Color.Fraction C V} {t : Circle.Cell} {u : Tape V} {i j : ArcId V}
    {x y : V} {r : Entry V} {K : Nat}

def stage (b : Town C V) (q : Color.Fraction C V) (t : Circle.Cell) :=
  turn (b.L q) (b.rotation q) (b.extent q) t
def origin (b : Town C V) (u : Tape V) (x : V) :=
  Channel.chosen b.sys.vs (u.map orient) (fun y => -b.release y) x
def peak (b : Town C V) (u : Tape V) (x : V) := b.release (origin b u x)
def excess (b : Town C V) (u : Tape V) (i : ArcId V) :=
  2*fare b.d (orient i)*max 0 (peak b u (orient i).2-Tail.a)
def penalty (b : Town C V) (u : Tape V) := sumOn u (excess b u)

theorem order (h : b.Ready) (q : Color.Fraction C V) (t : Circle.Cell) :
    Earlier (stage b q t) := by
  intro s m r n v x e
  have k := temporal h.schedule.plan.1 h.schedule.plan.2.1 m n v
  simp only [stage,turn,Circle.onTime,Bool.and_eq_true,decide_eq_true_eq] at e ⊢
  exact ⟨Rat.le_trans k e.1,e.2⟩

theorem under (h : b.Ready) (z : below (u.map orient) x y=true) :
    b.release y≤peak b u x := by
  have d : -peak b u x ≤ -b.release y := low_cost h.full (fun y => -b.release y) z
  grind

theorem bound (h : b.Ready) (k : (stage b q t).Routed u) (v : i∈u) :
    peak b u (orient i).2≤i.1.clock := by
  obtain ⟨j,m,p,n⟩ := subtree k (order h _ _) v
    (reaches b.sys.vs _ (fun y => -b.release y) _)
  have c := (k.details m).2.2.2
  rw [p] at c
  exact h.clocks q _ _ (k.details v).1 (Nat.le_trans c n)

theorem penalty_nn (b : Town C V) (u : Tape V) : 0≤penalty b u :=
  nn_sum (fun _ _ => Rat.mul_nonneg (Rat.mul_nonneg (by decide) (b.d.pos ..)) (by grind))
end Offline2087.Follow
