import Candidate.SeenValues
import Candidate.EntireDomain
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def InsideAt (k : Nat) (ds : Delivery) :=
  ∀ j,j<ds.length→archive[k+j]?=ds[j]?

theorem book_self : InsideAt 0 archive := by intro j _;rw [Nat.zero_add]
theorem InsideAt.left {d e : Delivery} (s : InsideAt k (d++e)) : InsideAt k d := by
  intro i m
  rw [s i (by rw [List.length_append];omega),List.getElem?_append_left m]

theorem InsideAt.right {d e : Delivery} (s : InsideAt k (d++e))
    (size : k+d.length=m) : InsideAt m e := by
  intro i n
  rw [←size,Nat.add_assoc,s (d.length+i) (by rw [List.length_append];omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem InsideAt.seen {ds : Delivery} (s : InsideAt k ds) (r : Request) (o : List Nat)
    (j : Nat) (e : r.menu.addr=k+j) (m : j<ds.length)
    (val : ds[j]?.bind (findWord o (scenarios r.menu.ask))=some n) :
    access r o=some n := by
  rw [access,e,s j m];exact val

def AllPaid (a : Area) (Q : Rat) (r : Request) (o : List Nat)
    (vs : List Invoice) := ∀ e∈vs,Supports a Q r o e

theorem more {a : Area} {Q : Rat} {r : Request} {o : List Nat} {i : Invoice}
    {vs : List Invoice} (k : Supports a Q r o i) (s : AllPaid a Q r o vs) :
    AllPaid a Q r o (i::vs) := by
  intro e n
  rcases List.mem_cons.mp n with rfl|p
  · exact k
  · exact s e p

theorem ended {a : Area} {Q : Rat} {r : Request} {o : List Nat} :
    AllPaid a Q r o [] := fun _ m => by contradiction

theorem push_page {a : Area} {Q : Rat} {r : Request} {o : List Nat} (vs : List Invoice)
    (z n : Nat) (d : access r o=some n)
    (m : vs.map Invoice.raw=unpackCombo 16 n) (p : Checks vs a z=true)
    (j : AllPaid a Q r o vs) : selectedCheck a Q r o=true := by
  exact by_rows m p j d

end OnlineRTSP.Deterministic.Columns

