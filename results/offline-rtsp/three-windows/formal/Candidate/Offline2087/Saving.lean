import Candidate.Offline2087.Crossings
import Candidate.Offline2087.Stages

namespace Offline2087.Rent
open OnlineRTSP OnlineRTSP.Network

def threshold : Nat := 4000000000000000
def gain := precision/2
theorem scale : (threshold:Rat)*gain=2 ∧ 0<(threshold:Rat) ∧ 0<gain := by
  decide +kernel

variable {C V : Type} {d : Space V} {g : Routes C V} {l : List (Payment V)}
theorem amount_nn (d : Space V) (g : Routes C V) : 0≤amount d g :=
  nn_sum (fun _ _ => d.pos ..)

theorem Rentable.light (v : Rentable d g l) (k : ∀ s∈l, 0<(hits g s.side).length)
    (large : precision*amount d g<total l) :
    gain*amount d g≤value d g (active g threshold l) := by
  have a := v.heavy threshold
  have n := amount_nn d g
  have b : total (l.filter (cutMany g threshold)) ≤ gain*amount d g := by
    apply Rat.le_of_mul_le_mul_left _ scale.2.1
    rw [←Rat.mul_assoc (threshold:Rat) gain,scale.1];grind
  have m := split_total l (cutMany g threshold)
  have c : Rentable d g (active g threshold l) := v.sub _
  apply Rat.le_trans _ (c.funded (fun s m => k s (List.mem_filter.mp m).1))
  unfold active;unfold gain at b ⊢;grind

theorem thin {s : Payment V} {q : Nat} (m : s ∈ active g q l) : (hits g s.side).length≤q := by
  have p := (List.mem_filter.mp m).2
  unfold cutMany at p;grind

namespace Ground
variable [DecidableEq V] {a : Ground V}

structure Bound (a : Ground V) (g : Routes C V) (l : List (Payment V)) : Prop where
  family : Laminar l
  legal : ∀ s∈l, a.Legal s
  small : ∀ s∈l, (hits g s.side).length≤threshold
  charged : gain*amount a.d g≤value a.d g l

theorem alternatives (h : a.Sound) (m : localIn a.xs g) :
    (∃ s : Payment V, a.Legal s ∧ hits g s.side=[]) ∨
    (sumOn a.tree (fare a.d) ≤ 2*amount a.d g ∧
     (sumOn a.tree (fare a.d) ≤ 2*precision*amount a.d g ∨ ∃ l, a.Bound g l)) := by
  obtain ⟨l,f,k,p,b⟩ := h.growth
  have t : Rentable a.d g l :=
    ⟨fun s q => Rat.le_of_lt (k _ q).positive,fun u q => b _ (m u q)⟩
  by_cases ex : ∃ s ∈ l, hits g s.side=[]
  · obtain ⟨s,z,y⟩ := ex
    exact .inl ⟨s,k s z,y⟩
  have n (s) (q : s ∈ l) : 0<(hits g s.side).length :=
    List.length_pos_iff.mpr (fun a => ex ⟨s,q,a⟩)
  have u := Rat.le_trans (t.funded n) (value_le ..)
  refine .inr ⟨by grind,?_⟩
  by_cases d : sumOn a.tree (fare a.d) ≤ 2*precision*amount a.d g
  · exact .inl d
  have sub : active g threshold l ⊆ l := fun _ m => (List.mem_filter.mp m).1
  exact .inr ⟨_,⟨fun s v r y => f s (sub v) r (sub y),fun s v => k s (sub v),
    fun _ v => thin v,t.light n (by grind)⟩⟩

end Ground
end Offline2087.Rent
