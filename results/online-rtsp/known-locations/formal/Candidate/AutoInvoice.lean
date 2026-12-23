import Candidate.CostEntries
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
theorem collected_page {a : Area} {Q : Rat} {r : Request} {o : List Nat} {vs : List Invoice}
    (j : AllPaid a Q r o vs) (z n : Nat) (d : access r o=some n)
    (m : vs.map Invoice.raw=unpackCombo 16 n) (p : Checks vs a z=true) :
    selectedCheck a Q r o=true :=
  push_page vs z n d m p j

theorem reused {a : Area} {Q : Rat} {e : Invoice} {r : Request} {o : List Nat}
    (h : Supports a Q r o e) (r' : Request) (o' : List Nat) (j : Nat)
    (eq : (translate r' j).forms o'=e.lines r o) : Supports a Q r' o' (labelFee e j) :=
  same_terms a Q r r' o o' e j eq h

end OnlineRTSP.Deterministic.Columns

