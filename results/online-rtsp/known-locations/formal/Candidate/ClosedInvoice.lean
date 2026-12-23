import Candidate.PackedInvoice
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {r : Request} {o : List Nat} {Q Z : Rat} {a : Area} {p : Probe}
    {rows : List Invoice} {projection : Invoice→Nat}

def cashAt (q : List Fee) (u : Nat) :=
  (prices slots u).all fun v => q.all fun e => decide (Slot.read e.price v.1 ≤ priceAt v.2)

def fitted (a : Area) (Q : Rat) :=
  a.corners.all (fun x => covered (atStatus Q x)) && (rays a).all (fun x => covered x.raw)

def goodQuote (a : Area) (Q : Rat) (r : Request) (o : List Nat) (h : Invoice) :=
  let q := h.lines r o
  !q.isEmpty && q.all (fun e => covered e.line) &&
    cashAt q h.slots && paidDot (rays a) Ray.raw q Fee.line h.rays &&
    paidDot a.corners (atStatus Q) q Fee.line h.vertices

structure Supports (a : Area) (Q : Rat) (r : Request) (o : List Nat) (h : Invoice) : Prop where
  edge : ∀ {x : Status} {j : Nat}, a.corners[j]?=some x →
    h.charge r o Q (.corner x)≤priceAt (read h.vertices j)
  ext : ∀ {x : Ray} {j : Nat}, (rays a)[j]?=some x →
    h.charge r o Q (.ray x)≤priceAt (read h.rays j)
  cash : ∀ {x : Slot} {j : Nat}, slots[j]?=some x →
    h.charge r o Q (.price x)≤priceAt (read h.slots j)

theorem quoted {t : Invoice} (h : fitted a Q=true) (ok : goodQuote a Q r o t=true) :
    Supports a Q r o t := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  simp only [goodQuote,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
  obtain ⟨⟨⟨⟨live,safe⟩,charge⟩,ray⟩,pts⟩ := ok
  have row : ∀ j∈t.lines r o,covered j.line=true := List.all_eq_true.mp safe
  refine ⟨?_,?_,?_⟩
  · intro x j m
    exact enough live (ready_upper (List.all_eq_true.mp left) row pts m)
  · intro x j m
    exact enough live (ready_upper (List.all_eq_true.mp right) row ray m)
  · intro x j m
    have atx := List.all_eq_true.mp charge _ (read_visible m t.slots)
    exact enough live (fun y w => of_decide_eq_true (List.all_eq_true.mp atx y w))

end OnlineRTSP.Deterministic.Columns

