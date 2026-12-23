import Candidate.ReadAfterDepot
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}

variable {stamp val : V→Rat}
    {visits : List (Listing.Station V)} {tr : Listing.Trip V} {mode : Bool} {parts : V→List V}
    {now H pay : Rat}

theorem Samples.invoice (b : Samples d pool se t o r A done pairs X stamp val)
    (h : Geometry d pool o se s t K) (full : ∀ v,v∈pool) (m : Outstanding d pool se t o done pairs)
    (q : Dated d r pool o C p) (home : HomeLine d pool o o targets line 0)
    (nonneg : 0≤A) (tally : 0<sumOn X val)
    (missed : ∀ y∈targets,y=o ∨ ∃ z, farMark d se t o r A z ∧ project d se t o z=y) :
    sumOn X val+via d o o line≤C-A+8*tau*C := by
  have marked : ∃ z,farMark d se t o r A z := by
    apply Classical.byContradiction
    intro no
    have k := sumOn_mono X (f:=val) (g:=fun _ => 0)
      (fun y w => by have a : ¬0<val y := fun u => no (b.marked h full m w u);grind)
    rw [sum_empty] at k;grind
  have st : Stamped d se t o o targets r A (farMark d se t o r A) := by
    constructor
    · intro z v;unfold farMark at v;have := d.pos o (project d se t o z);grind
    · intro z e
      refine ⟨[project d se t o z],rfl,?_,fun y hit => (missed y hit).imp_right Or.inr⟩
      rw [next_length,empty_length,Rat.add_zero];exact Rat.le_of_lt e
  have cap : PricesFrom d pool se s t o (farMark d se t o r A) (sumOn X val) := by
    intro x l e k
    exact Rat.le_trans (b.invoice_on h full m e k)
      (credit_total (label:=center d se t o) (upper_nonneg d pool se s t o x l) _)
  have bill := h.first_instant full q home st marked cap
  unfold backCost at bill;grind

theorem far_luggage (duty : Listing.PaidTrip d pool parts r o visits u time mode B H tr pay)
    (loc : LocatedList d pool se t o parts visits) (early : now+d.d o u≤time) :
    ∀ v ∈ (Listing.luggage visits tr.2.2).map Prod.fst,
      ∃ i, farMark d se t o r now i ∧ project d se t o i=v := by
  induction duty with
  | nil => simp [Listing.goHome,Listing.luggage]
  | @step a l x start flat b k charge late ask bill next run tail _ ih =>
    have le := run.run.1.later
    have begin : now+d.d o a.1≤charge.1.1 := by have := d.tri o x a.1;grind
    have rest := ih loc.later begin
    change ∀ v∈(Listing.luggage (a::l) (charge::late.2.2)).map Prod.fst, _
    rw [Listing.bag_cons];split
    · exact rest
    · rename_i debt
      intro v m
      rw [List.map_cons] at m
      rcases List.mem_cons.mp m with e|k
      · obtain ⟨i,hold,time⟩ := run.durable debt
        have p : i ∈ Listing.requirements a := run.run.2.subset (List.mem_append_right _ hold)
        have atx := (loc.labelled a (.head _)).all_at p
        exact ⟨i,by rw [farMark,atx];grind,atx.trans e.symm⟩
      · exact rest v k

end OnlineRTSP.Geo

