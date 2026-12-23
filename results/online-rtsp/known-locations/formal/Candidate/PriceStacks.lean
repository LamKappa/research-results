import Candidate.OffsetStability
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

structure Printed (l : List Fee) (s : List Sheet) (p : Nat) : Prop where
  alive : l≠[]
  prices : ∀ e∈l,∀ i∈prices slots p, Slot.read e.price i.1≤priceAt i.2
  has : ∀ e∈l,∃ a∈s,∃ w : List Fee, Sealed w Fee.line a ∧ e∈w

theorem Rows.stack {l : List Fee} (k : Rows l s p) : Printed l [s] p := by
  refine ⟨k.alive,?_,fun i m => ⟨s,.head _,l,k.shape,m⟩⟩
  intro e t j m
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp k.charges j m) e t)

theorem Printed.tandem {l w : List Fee} {a b : List Sheet} (l0 : Printed l a p)
    (w0 : Printed w b p) : Printed (l++w) (a++b) p := by
  refine ⟨by simp [l0.alive],?_,?_⟩
  · intro e t
    rcases List.mem_append.mp t with g|g
    · exact l0.prices e g
    · exact w0.prices e g
  · intro e m
    rcases List.mem_append.mp m with g|g
    · obtain ⟨s,j,h⟩ := l0.has e g
      exact ⟨_,List.mem_append_left _ j,h⟩
    · obtain ⟨s,j,h⟩ := w0.has e g
      exact ⟨_,List.mem_append_right _ j,h⟩

def fitEach (s t : Sheet) (a : List Sheet) (x y : Nat) :=
  a.all fun b => coveredPair s b x && t.tests b y

variable {r : Request} {o : List Nat} {e : Invoice} {panels : List Sheet}
theorem full_stack (pair : Separated G0 Q s t) (word : Printed (e.lines r o) panels e.slots)
    (fit : fitEach s t panels e.vertices e.rays=true) : Supports G0 Q r o e := by
  have k := List.all_eq_true.mp fit
  constructor
  · intro v j m
    apply enough word.alive
    intro a h
    obtain ⟨b,g,L,seal0,inside⟩ := word.has a h
    exact close_enough pair seal0 (Bool.and_eq_true_iff.mp (k b g)).1 m _ inside
  · intro v j m
    apply enough word.alive
    intro a h
    obtain ⟨b,g,L,seal0,inside⟩ := word.has a h
    exact pair.ray.pay seal0 (Bool.and_eq_true_iff.mp (k b g)).2 m _ inside
  · intro x j m
    apply enough word.alive
    intro y v
    rw [Probe.upper]
    exact word.prices y v (x,read e.slots j) (read_visible m e.slots)

end OnlineRTSP.Deterministic.Columns

