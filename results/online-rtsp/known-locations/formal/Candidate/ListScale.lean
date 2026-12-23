import Candidate.StateSize
import Candidate.AttendingBits
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool left : ∀ i, List (V i)} {o : ∀ i, V i} {d : ∀ i, Network.Space (V i)}
    {π : ∀ i, V i → Rat} {time delay K : I → Rat} {mode : I → Bool}
    {reads : I → Listing.Journal} {z : ∀ i, Refill.Payment (V i)}
    {out : ∀ i, Listing.Output (V i)}
variable {a0 : ∀ i, Listing.Station (V i)} {stops : ∀ i, List (Listing.Station (V i))}
    {x0 y0 : ∀ i, V i} {active : I → Bool} {ep : ∀ i, Refill.Episode (V i)}
    {token : ∀ i, Listing.Trip (V i)} {parts : ∀ i, V i → List (V i)}

variable {M : Nat}
theorem basis_sizes {V : Type} [Codec V] (l : List (Station V)) :
    OnlineRTSP.width (sizeOfList l)≤width l := by
  induction l with
  | nil => exact rat_limits.1
  | cons a l ih =>
    rcases a with ⟨x,j,r,k⟩
    simp only [size_cons,width_cons,width_pair]
    have v := width_add r (sizeOfList l)
    have := (rwidth r).1;omega

theorem Pool.station_range (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (data : Calc N s stops) :
    ∃ k, Bounded N k ∧ ∀ i, ScaledList (d i) (pool i) (stops i) (k i) := by
  obtain ⟨l,c,t⟩ := base.every_scale metric
  obtain ⟨m,v,u⟩ := base.edgeBits metric
  refine ⟨_,(c.plus v).plus data.bound,fun i => ⟨(t i).widen (by omega),?_,?_,?_⟩⟩
  · intro x y;have := u i x y;omega
  · intro front back e
    have a := basis_sizes back
    have := width_length front
    have k := width_append front back;rw [←e] at k
    omega
  · intro a h
    rcases a with ⟨x,j,r,k⟩
    have z := width_mem h
    simp only [width_pair] at z
    change OnlineRTSP.width r ≤ _
    have := (rwidth r).1;omega

end OnlineRTSP.Bit

