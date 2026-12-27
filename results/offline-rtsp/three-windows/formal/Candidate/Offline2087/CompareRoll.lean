import Candidate.Offline2087.Roll
namespace Offline2087.Roll
open OnlineRTSP OnlineRTSP.Network Quota Color Channel Circle Island
variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {r : Roll C V} {t : Cell} {i : C} {x : V} {e : Edge V}
    {g : Paint C V} {claim : V → C} {l : C → List V}

structure Charges (r : Roll C V) (l : C → List V) (claim : V → C) : Prop where
  pays : ∀ i, sumOn (Paint.closed r.home (l i)) (Comparison.offer r.home (r.b.marks i) r.b.d)
    ≤ r.b.sys.budget i
  center : ∀ i, ∀ x ∈ r.home::l i, r.central x=true
  counted : ∀ i, (l i).length≤r.K+3*r.b.sys.vs.length
  arrived : ∀ x, r.central x=true → x ∈ r.home::l (claim x)
  asleep : ∀ i, r.b.live i=false → l i=[]

theorem Base.trace (h : r.Base) (p : r.Compared g claim) :
    ∃ l, Charges r l claim := by
  have each (i : C) :=
    Comparison.tour r.b.d r.home (r.b.marks i) (f:=r.central)
      (fun x k => Or.elim k (fun e => by rw [e];exact h.center) (h.contains i x))
      h.good.full h.good.schedule.data.vs_clean (p.odd i) (p.linked i)
  let u := fun i => Classical.choose (each i)
  have a := fun i => Classical.choose_spec (each i)
  refine ⟨fun i => if r.b.live i then u i else [],?_,?_,?_,?_,?_⟩
  · intro i
    split
    · exact Rat.le_trans (a i).2.2.2 (p.cost _)
    · have k : Comparison.offer r.home (r.b.marks i) r.b.d (r.home,r.home)=0 :=
        Comparison.gate_fee _ (.inl rfl) (.inl rfl)
      change Comparison.offer _ _ _ _ + 0≤_
      rw [k,Rat.zero_add];exact h.good.schedule.funded _
  · intro i x m
    split at m
    · exact (a i).2.1 x m
    · rw [List.mem_singleton.mp m];exact h.center
  · intro i;split
    · exact Nat.le_trans (a i).1 (Nat.add_le_add (p.length i) (Nat.le_refl _))
    · exact Nat.zero_le _
  · intro x v
    rw [ite_eq_left (p.opens x)]
    exact (a (claim x)).2.2.1 x (p.service x) v
  · intro i m;simp [m]

def ghosts (r : Roll C V) := r.b.sys.vs.filter (fun v => !r.central v)
def targets (r : Roll C V) (claim : V → C) (v : V) :=
  if r.central v then claim v else r.b.axis.late
def travel (r : Roll C V) (l : C → List V) (i : C) :=
  if i=r.b.axis.late then r.ghosts++l i else l i

theorem tours (h : r.Base) (p : r.Compared g claim) (v : Charges r l claim) (t : Cell) :
    (r.caseOf t).Tours (r.travel l) (r.targets claim) r.budget := by
  constructor
  · intro i
    unfold travel budget
    have u := v.counted i
    have z : r.ghosts.length≤r.b.sys.vs.length := List.length_filter_le ..
    split
    · rw [List.length_append];omega
    · omega
  · intro x
    change (r.b.live (r.targets claim x) && decide (r.b.number x≤r.b.axis.rank (r.targets claim x)))=true
    rw [Bool.and_eq_true,decide_eq_true_eq,targets]
    split
    · exact ⟨p.opens _,p.late _⟩
    · exact ⟨h.latest,h.good.axis.latest (h.good.priority _)⟩
  · intro x
    rw [targets]
    split
    · next live =>
      have m := v.arrived x live
      rw [travel];split
      · rcases List.mem_cons.mp m with e|a
        · rw [e];exact .head _
        · exact .tail _ (List.mem_append_right _ a)
      · exact m
    · next k =>
      rw [travel,ite_eq_left rfl]
      exact .tail _ (List.mem_append_left _ (List.mem_filter.mpr ⟨h.good.full _,by grind⟩))
end Offline2087.Roll
