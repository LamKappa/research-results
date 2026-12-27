import Candidate.Offline2087.DirectionCost
import Candidate.Offline2087.LayerAll
namespace Offline2087.Channel.Layers
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Distribution Offer
variable {V : Type} [DecidableEq V] {L : Layers V} {l pre : List Slot} 
theorem size_out (L : Layers V) (l : List Slot) :
    (L.direct l).length ≤ 1+l.length*Split.overhead L.vs := by
  induction l with
  | nil => simp [direct]
  | cons s l ih =>
    rw [direct,next,Distribution.map,List.length_map,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Split.count ..) (by omega)

theorem fine_direct {D : Nat} (h : L.Balanced) (e : L.slots=pre++l)
    (amount : ∀ s ∈ L.slots, ∀ v, IntegralAt D (L.demand s v))
    (price : ∀ s ∈ L.slots, Split.lattice D (L.price s)) :
    fine D (L.direct l) := by
  induction l generalizing pre with
  | nil =>
    intro v k;obtain rfl := List.mem_singleton.mp k;exact IntegralAt.one _
  | cons s l ih =>
    have sub : s::l ⊆ L.slots := by rw [e];exact fun _ m => List.mem_append_right _ m
    have head := sub (List.mem_cons_self ..)
    have q : L.slots=(pre++[s])++l := by rw [e,List.append_assoc,List.singleton_append]
    have p := h.loop q
    have data := Split.exact_masses (h.step p e) (ih q) (price _ head)
      (amount _ head) (fun v => IntegralAt.sum (fun u m => amount _ (sub m) v))
    intro x m
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
    exact data _ k

def pricesAt (L : Layers V) (t : Slot) :=
  L.vs.map (L.demand t) ++ (Network.complete L.vs).map (L.price t)
def scaleOf (L : Layers V) := OnlineRTSP.Flow.common id (L.slots.flatMap L.pricesAt)

theorem fine_out (h : L.Balanced) (k : Nat) : fine L.scaleOf (L.direct (L.suffix k)) := by
  have funds (t : Slot) (a : t ∈ L.slots) (r : Rat) (m : r ∈ L.pricesAt t) :
      IntegralAt L.scaleOf r :=
    IntegralAt.common _ _ (List.mem_flatMap.mpr ⟨t,a,m⟩)
  apply fine_direct h (L.decomposes k)
  · intro t a v
    exact funds t a _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,h.full v,rfl⟩))
  · intro t a e
    exact funds t a _ (List.mem_append_right _
      (List.mem_map.mpr ⟨e,Stored.all_edges L.vs h.full e,rfl⟩))


variable [Codec V]
theorem cap_out (h : L.Balanced) (k : Nat) :
    Bit.width (L.direct (L.suffix k)) ≤ ceilingSize (Bit.width L.slots)
      (Bit.width (Network.complete L.vs)) L.vs.length L.slots.length
        (Network.complete L.vs).length (digits L.scaleOf) := by
  have u := h.loop (L.decomposes k)
  have d : 0<L.scaleOf := OnlineRTSP.Flow.common_positive ..
  refine rows_limit d u.norm.1 (by rw [u.norm.2];exact Rat.le_refl) (fine_out h _)
    (fun x m => tape_width h.toGood (u.rows _ m).1) ?_
  exact Nat.le_trans (L.size_out _) (Nat.add_le_add (Nat.le_refl _)
    (Nat.mul_le_mul_right _ (show (L.suffix k).length ≤ L.slots.length by
      rw [suffix,List.length_drop];omega)))

end Offline2087.Channel.Layers
