import Candidate.Offline2087.SecondPrice
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Offer Color Channel Quota
open Tail (cap)
variable {C V : Type} [DecidableEq C] [DecidableEq V] {b : Town C V} {q : Color.Fraction C V}
theorem phase (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    let x := (record b q).1
    0 < Circle.mid x.1 ∧ Circle.mid x.1 < b.extent q ∧
    x.2 ∈ (turn (b.L q) (b.rotation q) (b.extent q) x.1).all := by
  have p : 0<b.extent q := by grind
  let x := (record b q).1
  have q₀ := (report h v big).1
  have p₀ : x ∈ (((b.data q).phases (b.rotation q) p).combine
      (choices (h.timed v).toGood (b.rotation q) (b.extent q))).rows := q₀
  obtain ⟨u,r⟩ := (Mix.combine_mem ..).mp p₀
  have b₀ := Circle.mid_range (l:=(b.data q).mesh (b.rotation q)) (u:=x.1) p u
  exact ⟨b₀.1,b₀.2,r⟩

theorem pre_ok (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    Paint.Loops b.axis b.marks (pre b q) ∧
    ∀ i, Paint.bill b.axis b.d (pre b q) i ≤ max 0 (Tail.a-b.axis.left i)+
      Pre.reserve b.axis.labels.length b.D b.price := by
  have p : 0<b.extent q := by grind
  have t := h.factor v p
  refine ⟨Pre.feasible h.axis h.present,?_⟩
  exact Pre.fee h.axis h.dia b.price_nonneg big t.1 t.2.2
    (Orbit.rotate_lined (h.circle v p) _) (report h v big).2.2.2

theorem residual_ok (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q) :
    even (residual b q) ∧ sumOn (residual b q) (fare b.d)+debt b q/cap ≤ Tail.cap+3*b.price+limit := by
  obtain ⟨_,a,c,_⟩ := report h v big
  constructor
  · intro x
    rw [Follow.residual,odd_join,odd_join x b.tree b.tree,a,endsOdd]
    simp
  · rw [Follow.residual,sum_append,sum_append b.tree]
    unfold Town.price at *;grind

/- If a component cannot be reached from the depot, each of its
customers has a real pre-walk occurrence of adequate rank in that component. -/
set_option maxHeartbeats 1000000 in
theorem contacts (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q)
    (x : V) (S : V → Bool) (locality : ConstantOn S (residual b q))
    (outside : S b.sys.root=false)
    (gone : ∀ i, b.number x≤b.axis.rank i → ∀ y ∈ vertices (pre b q i), S y=false) :
    S x=false := by
  let z := (record b q).1
  have f : ConstantOn S (kept b q) := fun _ m => locality _
    (List.mem_append_left _ (List.mem_append_left _ m))
  have t : ConstantOn S b.tree := fun _ m => locality _
    (List.mem_append_right _ (List.mem_append_left _ m))
  have avoid (y) (m : y ∈ b.sys.ports) : S y=false := by
    have r := h.bridge (fun v => !(S v)) (fun i k => by rw [List.mem_singleton.mp k,outside];rfl)
      (fun e k => by dsimp only;rw [t _ k]) y m
    simpa using r
  have rel (u : Rat) (m : b.release x ≤ u) : b.number x ≤ b.axis.rank (b.axis.place u) :=
    h.axis.last (h.priority x) m
  have k := phase h v big
  have fm : ConstantOn S (remains (b.L q) b.d (b.rotation q) z (record b q).2.1) := f
  apply responsible (h.timed v) big (h.clocks q x) k.2.2 fm avoid
  · intro y time used
    have m : (y,seenAt (b.L q) b.d (b.rotation q) z y) ∈ shifted b q :=
      Orbit.rotate_mem.mpr ⟨_,Orbit.moment_mem (h.all v y),rfl⟩
    have showVisit := Pre.arc (c:=b.axis) (l:=shifted b q)
      (p:=(y,seenAt (b.L q) b.d (b.rotation q) z y)) h.axis b.anchor (record b q).2.1 m used
    exact gone _ (rel _ time) y showVisit
  · intro j _ time y m
    have showVisit := Pre.visibility (c:=b.axis) (j:=j) (x:=y) b.anchor (shifted b q) (record b q).2.1 m
    exact gone _ (rel (Offer.Flow.time j) time) y showVisit
end Offline2087.Follow

