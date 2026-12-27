import Candidate.Offline2087.Directed
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Offer Distribution
variable {V : Type}
namespace Layers
variable [DecidableEq V] {L : Layers V} {l pre : List Slot} {x : V}
theorem Balanced.timely (h : L.Balanced) (e : L.slots=pre++l) (due : L.target l x=1)
    {v} (m : v ∈ L.direct l) : L.eligible (L.need x) x ∨ uses v.1 x := by
  by_cases port : x ∈ L.ports
  · exact .inl (.inl port)
  induction l generalizing pre v with
  | nil => change (0:Rat)=1 at due;grind
  | cons s l ih =>
    have z : L.slots=(pre++[s])++l := by rw [e,List.append_assoc,List.singleton_append]
    have a := h.loop z
    by_cases ready : L.need x ≤ s.number
    · have b := h.loop e
      have need := b.quota x
      rw [due] at need
      have r := sure b.norm need v m
      simp only [base,rootAt,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,enters] at r
      rcases r with (p|⟨t,k,w⟩)|u
      · contradiction
      · refine .inl (.inr ⟨t,by rw [e];exact List.mem_append_right _ k,?_,w⟩)
        have rank := h.rank
        rw [e,List.pairwise_append,List.pairwise_cons] at rank
        rcases List.mem_cons.mp k with rfl|t
        · exact ready
        · exact Nat.le_trans ready (rank.2.1.1 _ t)
      · exact .inr u
    · have late := h.toGood.past_zero e (by omega) port
      obtain ⟨w,n,rfl⟩ := List.mem_map.mp m
      obtain ⟨q,k,same⟩ := (h.step a e).result.2.1.lineage w n
      obtain ⟨y,b,rfl⟩ := List.mem_map.mp k
      change w.1.1=y.1 at same
      rcases ih z late b with root|⟨i,t,p⟩
      · exact .inl root
      · exact .inr ⟨i,List.mem_append_right _ (by rw [same];exact t),p⟩


theorem Balanced.reached (h : L.Balanced) {t} (m : t ∈ L.direct L.slots) (x : V) (P : V → Prop)
    (base : ∀ v, L.eligible (L.need x) v → P v)
    (step : ∀ i ∈ t.1, L.need x≤i.1.number → P (orient i).1 → P (orient i).2) : P x := by
  by_cases k : x ∈ L.ports
  · exact base _ (.inl k)
  have z : L.target L.slots x=1 := by rw [h.sum,ite_eq_right k]
  have g := ((h.loop (pre:=[]) (l:=L.slots) rfl).rows t m).1
  rcases h.timely (pre:=[]) (l:=L.slots) rfl z m with u|⟨i,a,b⟩
  · exact base _ u
  · have y := (g.details a).2.2.2
    rw [b] at y
    exact b ▸ g.back P base step i a y
end Layers
end Offline2087.Channel
