import Candidate.Offline2087.Timely
import Candidate.Offline2087.Acquired
import Candidate.Offline2087.RowChoice
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Offer Price Payment

theorem Pieces_time {s : Slot} (c : Pieces.Clean s) {j : Nat} (b : j<3)
    (e : s.tag≤j) : s.clock ≤ Offer.Flow.time j := by
  have h := c.last
  have n := c.nn
  have t := Pieces.order
  have x : s.tag=0 ∨ s.tag=1 ∨ s.tag=2 := by omega
  have y : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases x with m|m|m <;> rcases y with rfl|rfl|rfl <;> try omega
  all_goals
    rw [m] at h
    simp (config:={decide:=true}) only [Pieces.right,Offer.Flow.time] at h ⊢
    grind

theorem window_range {j : Nat} (b : j<3) :
    0≤Offer.Flow.time j ∧ Offer.Flow.time j≤Tail.d := by
  have y : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases y with rfl|rfl|rfl <;> decide +kernel

variable {V : Type} [DecidableEq V] {L : Layers V} {d : Space V} {R : Rotation V}
    {x : V} {r : Rat} {S : V → Bool} {z : Entry V} {w : Walks V}
def Due (L : Layers V) (x : V) (r : Rat) :=
  ∀ s ∈ L.slots, L.need x ≤ s.number → r≤s.clock

theorem early_forbidden (a : L.Timed d) (req : Due L x r) {j : Nat} (b : j<3)
    (late : Offer.Flow.time j < r) :
    values (L.rights x) j=0 := by
  rw [a.toGood.income]
  apply Eq.trans _ (all_zero L.slots)
  apply sumOn_congr
  intro s m
  split
  · next t =>
    have cost := Pieces_time (a.bands _ m) b (of_decide_eq_true t)
    have pos := (a.demand _ m x).1
    by_cases u : 0<L.demand s x
    · have := req s m (a.order _ m x u);grind
    · grind
  · rfl

def seenAt (L : Layers V) (d : Space V) (R : Rotation V) (z : Entry V) (x : V) :=
  Circle.atPhase (L.extent d) (R.chosen x) z.1
def remains (L : Layers V) (d : Space V) (R : Rotation V) (z : Entry V) (w : Walks V) :=
  (L.flow d).output d ((L.flow d).assign (candidate (L.flow d) z)) ((L.flow d).offsets R z) w

theorem responsible (a : L.Timed d) (big : 36/25<L.extent d) (req : Due L x r)
    (row : z.2 ∈ (turn L R (L.extent d) z.1).all)
    (const : ConstantOn S (remains L d R z w))
    (avoid : ∀ y ∈ L.ports, S y=false)
    (outside : ∀ y, r ≤ seenAt L d R z y →
      (Circle.early (seenAt L d R z y) || Circle.rear (seenAt L d R z y))=true → S y=false)
    (windows : ∀ j<3, r≤Offer.Flow.time j →
      ∀ y ∈ Offer.Flow.tourList w j, S y=false) :
    S x=false := by
  let l := turn L R (L.extent d) z.1
  let u := z.2.1
  let f := L.flow d
  let b := f.assign (panel f u)
  let o := f.offsets R z
  have h : l.Good := turned a.toGood _ _ _
  have data : f.Data := a.windows big
  have g := ((h.campaign (pre:=[]) (l:=l.slots) rfl).rows _ row).1
  have rank (i : ArcId V) (m : i ∈ u) (p : L.need x≤i.1.number)
      (j : Nat) (k : j<3) (t : Offer.Flow.time j<r) : j<i.1.tag := by
    have q : i.1 ∈ L.slots := (g.details m).1
    have u := req i.1 q p
    by_cases e : i.1.tag ≤ j
    · have := Pieces_time (a.bands _ q) k e;grind
    · omega
  let path := fun y => ∀ j<3, Offer.Flow.time j<r → below (late u j) y x=true
  apply h.reached row x (fun y => path y → S y=false) _ _ (fun _ _ _ => here ..)
  · intro y root _
    rcases root with p|⟨s,m,k,t⟩
    · exact avoid y p
    · change Circle.onTime s.clock (seenAt L d R z y)=true at t
      rw [Circle.onTime,Bool.and_eq_true,decide_eq_true_eq] at t
      exact outside _ (Rat.le_trans (req s m k) t.1) t.2
  · intro i m k prev tail
    have miss (j : Nat) (hj : j<3) (time : (panel f u).start i≤j) : r≤Offer.Flow.time j := by
      by_cases t : Offer.Flow.time j<r
      · have p := ready_at (L:=l) data h.full rfl g m time (rank _ m k j hj t)
        have v : 0<values (L.rights x) j := positiveBelow (f:=f) h.full p (tail j hj t)
        rw [early_forbidden a req hj t] at v;grind
      · grind
    by_cases retained : b.retain f.vs d f.r o w i=true
    · have t : orient i ∈ remains L d R z w :=
        List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨m,retained⟩,rfl⟩
      rw [←const _ t]
      apply prev
      intro j hj time
      have v : orient i ∈ late u j := late_mem.mpr ⟨i,m,rank _ m k j hj time,rfl⟩
      apply lower_closure (fun _ u => u) _ (tail j hj time)
      exact going v _ (here ..)
    · have no : b.retain f.vs d f.r o w i=false := by grind
      rcases (b.deleted f.vs d f.r o w i).mp no with ⟨p,y⟩|⟨p,y⟩|⟨p,y⟩|⟨p,y⟩
      · have q := miss _ y (Nat.le_refl _)
        have d₀ := (window_range y).2
        have v : Circle.rear (seenAt L d R z (orient i).2)=true := p
        apply outside _ _ (by rw [v,Bool.or_true])
        have v' := (of_decide_eq_true v).1
        exact Rat.le_trans q (Rat.le_trans d₀ v')
      · exact windows 0 (by decide) (miss 0 (by decide) p) _ y
      · exact windows 1 (by decide) (miss 1 (by decide) p) _ y
      · exact windows 2 (by decide) (miss 2 (by decide) p) _ y
end Offline2087.Channel
