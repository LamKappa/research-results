import Candidate.StorageScale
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

def frames {V0 : Type} (f : Book) (d : Network.Space V0) [DecidableEq V0]
    (pool : List V0) (π : V0 → Rat) (x0 : V0) (time : Rat) (m : Bool)
    (stops : List (Station V0)) (b H : Rat) (l : List (Station V0)) :=
  Listing.frame f d pool π (x0,time,m,sizeOfList stops,b,H) l

theorem Pool.frames_fit (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (data : Calc N s stops) (t : Ready N s time) (a : Ready N s b) (c : Ready N s H)
    (valid : ∀ i, Admissible (pool i) (parts i) (stops i))
    (cash : ∀ i, Listing.Feasible (stops i) (b i) (H i))
    (strict : ∀ i x y, (d i).d x y=0 → x=y)
    {f : Book} (f0 : ClosedBook f) (dates : ∀ i, V i → Rat) (x : ∀ i, V i) (m : I → Bool) :
    Bounded (fun j : Visit stops => N j.i)
      (fun j => width (frames f (d j.i) (pool j.i) (dates j.i) (x j.i)
        (time j.i) (m j.i) (stops j.i) (b j.i) (H j.i) j.prev)) := by
  obtain ⟨k,hk⟩ := sufficient_factor
  obtain ⟨q,d0,g0⟩ := base.station_range metric data
  have length : Bounded (fun j : Visit stops => N j.i) (fun j => j.prev.length) :=
    (data.asDisplay.num.bound.reindex Visit.i).le Visit.steps
  have budget := allowance_cap (k+5) (d0.reindex Visit.i) length (t.reindex Visit.i)
    (a.reindex Visit.i) (c.reindex Visit.i)
  apply (allocate_bound (base.bound.reindex Visit.i) (data.bound.reindex Visit.i) budget length).le
  intro j
  have ok := valid j.i
  have co := cash j.i
  have grow := g0 j.i
  rw [j.eq] at ok co grow
  have thin := frame_bound (π:=dates j.i) hk f0 (strict j.i) ok grow co (x j.i) (time j.i) (m j.i)
  have typed : historyBound (allowance (k+5) (q j.i) j.prev.length (time j.i) (b j.i) (H j.i))
      (frames f (d j.i) (pool j.i) (dates j.i) (x j.i) (time j.i) (m j.i)
        (stops j.i) (b j.i) (H j.i) j.prev) := by
    rw [frames,j.eq];exact thin
  have link := frame_stations f (d j.i) (pool j.i) (dates j.i)
    (x j.i,time j.i,m j.i,sizeOfList (stops j.i),b j.i,H j.i) j.prev
  refine record_list (base.full _) typed ?_ ?_
  · intro z e
    rw [j.eq];apply List.mem_append_left
    rw [←link];exact List.mem_map.mpr ⟨z,e,rfl⟩
  · have w := congrArg List.length link
    rw [List.length_map] at w;exact Nat.le_of_eq w

end OnlineRTSP.Bit

