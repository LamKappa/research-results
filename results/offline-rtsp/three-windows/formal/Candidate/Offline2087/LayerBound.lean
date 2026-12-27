import Candidate.Offline2087.LayerCode
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Distribution

namespace Layers
variable {V : Type} (L : Layers V)

def listAt [DecidableEq V] (t : Slot) :=
  L.vs.map (L.demand t) ++ (Network.complete L.vs).map (L.directed t)
def scale [DecidableEq V] := OnlineRTSP.Flow.common id (L.slots.flatMap L.listAt)
def suffix (k : Nat) := L.slots.drop (L.slots.length-k)
def priorTo (k : Nat) := L.slots.take (L.slots.length-k)
theorem decomposes (k : Nat) : L.slots = L.priorTo k ++ L.suffix k :=
  (List.take_append_drop ..).symm

variable [DecidableEq V] [Codec V] {L}

omit [Codec V] in
theorem fine_all (h : L.Good) (k : Nat) : fine L.scale (L.make (L.suffix k)) := by
  have funds (t : Slot) (a : t ∈ L.slots) (r : Rat) (m : r ∈ L.listAt t) :
      IntegralAt L.scale r :=
    IntegralAt.common _ _ (List.mem_flatMap.mpr ⟨t,a,m⟩)
  apply fine_make h (L.decomposes k)
  · intro t a v
    exact funds t a _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,h.full v,rfl⟩))
  · intro t a e
    exact funds t a _ (List.mem_append_right _
      (List.mem_map.mpr ⟨e,Stored.all_edges L.vs h.full e,rfl⟩))

def tapeCap (w g m : Nat) := ((w+(g+3+1)+1)+1)*m+1
def ceilingSize (w g m r n b : Nat) := tableCap (tapeCap w g m) (1+r*(m*(n+m))) b

theorem tape_width (h : L.Good) {u : Tape V} (r : L.Routed u) :
    Bit.width u ≤ tapeCap (Bit.width L.slots) (Bit.width (Network.complete L.vs)) L.vs.length := by
  have p := Quota.sum_subset (w:=fun _ => 1) r.simple
    (show (u.map (fun i => (orient i).2)) ⊆ L.vs from fun _ _ => h.full _)
    (fun _ _ => by grind)
  rw [sumOn_constant,sumOn_constant,Rat.mul_one,Rat.mul_one,List.length_map] at p
  have z := Rat.natCast_le_natCast.mp p
  unfold tapeCap
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left _ z) (Nat.le_refl 1))
  apply Bit.width_list
  intro e m
  have s := Bit.width_mem (r.details m).1
  have t := Bit.width_mem (Stored.all_edges L.vs h.full e.2.1)
  change Bit.width (e.1,e.2.1,e.2.2) ≤ _
  rw [Bit.width_pair,Bit.width_pair]
  exact Nat.add_le_add (Nat.add_le_add s
    (Nat.add_le_add (Nat.add_le_add t (Bit.width_bool _)) (Nat.le_refl _))) (Nat.le_refl _)

theorem cap (h : L.Good) (k : Nat) :
    Bit.width (L.make (L.suffix k)) ≤ ceilingSize (Bit.width L.slots)
      (Bit.width (Network.complete L.vs)) L.vs.length L.slots.length
        (Network.complete L.vs).length (digits L.scale) := by
  have u := h.campaign (L.decomposes k)
  have d : 0<L.scale := OnlineRTSP.Flow.common_positive ..
  refine rows_limit d u.norm.1 (by rw [u.norm.2];exact Rat.le_refl) (fine_all h _)
    (fun x m => tape_width h (u.rows _ m).1) ?_
  exact Nat.le_trans (L.support _) (Nat.add_le_add (Nat.le_refl _)
    (Nat.mul_le_mul_right _ (show (L.suffix k).length ≤ L.slots.length by
      rw [suffix,List.length_drop];omega)))

end Layers
end Offline2087.Channel
