import DD.AccessBound
/-!
§§4–5 conditional late-forest calculus. Each accepted move reduces the
same three-mode comparison, including the branch sent to its sibling.
The price of an outward turn is on the sending branch only.
-/
namespace DD.Late
open KSum Finset
noncomputable section

/-- p includes the incoming stem. y is the sibling's nearest distance,
z is the actual saving reserved for a turn to that sibling. -/
structure Bound (p : Port) (M : Prop) (x y z cost : ℝ) : Prop where
  nonneg : 0 ≤ z
  normal : p.o ≤ cost
  closed : M → p.c ≤ cost + z
  served : M → p.s ≤ cost + x
  turn : 0 < z → p.o + y ≤ cost

variable {a b : Port} {M N : Prop} {x y w H L P Q z z' v d : ℝ}

theorem Bound.quiet (p : Port) (m : Prop) (t b cost : ℝ)
    (h : p.lawful) (paid : m → p.c ≤ cost)
    (dry : ¬m → p.o ≤ cost) (land : m → p.wait ≤ t) : Bound p m t b 0 cost := by
  refine ⟨le_rfl,?_,?_,?_,fun e => False.elim ((lt_irrefl _) e)⟩
  · by_cases hm : m
    · exact h.2.1.trans (paid hm)
    · exact dry hm
  · intro hm;rw [add_zero];exact paid hm
  · intro hm
    have a := land hm
    unfold Port.wait at a
    linarith [paid hm]

theorem both_wet (u : Bound a M x y z P) (v : Bound b N y x z' Q)
    (hm : M) (hn : N) : (a.join b).c ≤ P+Q := by
  by_cases hu : 0 < z
  · linarith [Port.chosen a b, u.turn hu, v.served hn]
  by_cases hv : 0 < z'
  · linarith [Port.chosen_rev a b,v.turn hv,u.served hm]
  linarith [Port.cheaper a b,u.closed hm,v.closed hn]

/-- The two-cluster exchange can use either direction, even if its
saving depends on the actual realization. -/
theorem joint_wet (u : Bound a M x y 0 P) (v : Bound b N y x 0 Q)
    (hm : M) (hn : N)
    (fee : d ≤ max 0 (max (a.premium - b.wait) (b.premium - a.wait))) :
    (a.join b).c ≤ P+Q-d := by
  have h := u.closed hm
  have k := v.closed hn
  have s := Port.saved a b
  have t := Port.saved b a
  rw [Port.join_comm b a] at t
  rw [le_sub_comm]
  refine fee.trans (max_le (by linarith [Port.cheaper a b]) (max_le ?_ ?_))
  · linarith [le_max_right (0:ℝ) (a.premium - b.wait)]
  · linarith [le_max_right (0:ℝ) (b.premium - a.wait)]

theorem drop_left (u : Bound a M x y z P) (v : Bound b N y x z' Q) (hn : N) :
    (a.join b).c ≤ P+Q+y := by
  linarith [Port.chosen a b, u.normal,v.served hn]

theorem reserve_left (u : Bound a M x y z P) (v : Bound b N y x 0 Q)
    (hn : N) (save : d ≤ max 0 (y-b.wait)) : (a.join b).c ≤ P+Q+y-d := by
  rcases le_total (y-b.wait) 0 with hz|hz
  · rw [max_eq_left hz] at save
    linarith [drop_left u v hn]
  · rw [max_eq_right hz] at save
    unfold Port.wait at save
    linarith [Port.chosen a b, u.normal,v.closed hn]

theorem outward (u : Bound a M x y z P) (v : Bound b N y x z' Q) (hn : N)
    (hs : 0 ≤ L) (hp : 0 ≤ d) (cap : d ≤ H) (prof : d ≤ y-w-L) :
    Bound ((a.join b).edge w) (M ∨ N) (w+H) L d (P+Q+y-d) := by
  have svc : (a.join b).s ≤ P + Q + y :=
    (min_le_right ..).trans (by linarith [u.normal,v.served hn])
  have op : ((a.join b).edge w).o ≤ P+Q+w := by
    apply (min_le_right ..).trans
    change a.o+b.o+w ≤ P+Q+w
    linarith [u.normal,v.normal]
  refine ⟨hp,by linarith,fun _ => ?_,fun _ => ?_,fun _ => by linarith⟩
  · change (a.join b).c ≤ _
    linarith [drop_left u v hn]
  · change (a.join b).s+w ≤ _
    linarith

/-- The uppermost turn pays the outside anchor charge b. -/
theorem exit [Decidable M] (h : Bound a M x y z P) :
    (if M then min a.c (a.o+y) else a.o+y) ≤ P + (if M then 0 else y) := by
  by_cases m : M
  · rw [ite_eq_left m,ite_eq_left m,add_zero]
    rcases lt_or_ge 0 z with pos|neg
    · exact (min_le_right ..).trans (h.turn pos)
    · exact (min_le_left ..).trans (by linarith [h.closed m])
  · rw [ite_eq_right m,ite_eq_right m]
    exact add_le_add h.normal le_rfl

end
end DD.Late
