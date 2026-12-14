import ST.Orders
namespace ST
open KSum Deal Local

variable {I R M V : Type} [DecidableEq I] {g g' : LiveSet V I} {s : Sheet V R}
    {D F : Finset I} {u : Mode I R} {m : Family I R M} {out : M → Outcome}
    {c : R → ℝ}

theorem intact (a : Mode.Valid s g u) (b : Mode.Valid s g' u)
    (hc : ∀ r ∈ u.area, 0 ≤ c r)
    (p : 0 < u.cutback s g c) (h : u.stays (g.used \ F))
    (same : ∀ r ∈ u.area, users s g' r = users s g r ∩ F) :
    tab s g g' (g.used \ F) u c ≤ ∑ r ∈ u.area, surplus s g g' (g.used \ F) c r := by
  have hd : 3≤u.d := by have := a.fee;omega
  have st := stay hc u.lane (pop s g) (pop s g') u.floor hd
    (fun _ hr => b.proper hr) (fun r hr => (normal_case (same r hr)).1)
  have eq : ∑ r ∈ u.area, (reserve (u.lane r) u.d (pop s g r) (pop s g' r):ℝ)*c r =
      (∑ i ∈ g.used \ F, u.levy s g c i) +
      ∑ r ∈ u.area, surplus s g g' (g.used \ F) c r := by
    rw [Mode.levy_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have dis : Disjoint (g.used \ F) u.keys :=
      (show Disjoint (g.used \ F) (u.keys ∪ u.guard) from h).mono_right Finset.subset_union_left
    have e : (g.used \ F) ∩ (users s g r \ u.keys) = users s g r ∩ (g.used \ F) := by
      ext i
      simp only [Finset.mem_inter,Finset.mem_sdiff]
      have n : i ∈ g.used → i ∉ F → i ∉ u.keys :=
        fun k l => Finset.disjoint_left.mp dis (Finset.mem_sdiff.mpr ⟨k,l⟩)
      grind
    have z := (normal_case (same r hr)).2.2
    rw [e,show (users s g r ∩ (g.used \ F)).card = _ from z,surplus,z,
      reserve,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,add_mul,mul_assoc]
    rfl
  rw [eq] at st
  change u.cutback s g c - u.cutback s g' c ≤ _ at st
  have t : (u.flags (g.used \ F)).count = 0 := by rw [h.flag];rfl
  unfold Mode.stays at h
  rw [tab,Mode.due_sum a c _ p,(no_core a t c).1,ite_eq_left h]
  have k := mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((g.used \ F) ∩ u.guard).card) p.le
  linarith

theorem Reply.pays (q : Reply g g' F m out) (ok : Valid s g m) (hc : ∀ r ∈ s.rows, 0 ≤ c r)
    {k} (hk : k ∈ m.live) (pay : CanPay s g (g.used \ F) (m.spec k) c (out k)) :
    tab s g g' (g.used \ F) (m.spec k) c ≤
      ∑ r ∈ (m.spec k).area, surplus s g g' (g.used \ F) c r := by
  have a := ok.mode k hk
  have hn : ∀ r ∈ (m.spec k).area, 0 ≤ c r := fun r hr => hc r (a.area hr)
  rcases pay with ⟨eq,lo⟩|⟨p,_,src,srcOk,le⟩
  · have neat := fun r hr => q.plain ok hk (r:=r) hr eq
    have free := Finset.sum_nonneg (s:=(m.spec k).area)
      (fun r hr => surplus_nn (neat _ hr) (hn r hr))
    by_cases p : 0 < (m.spec k).cutback s g c
    · by_cases z : (m.spec k).stays (g.used \ F)
      · exact intact a (q.keep ok hk z) hn p z neat
      exact (only_guard a hn p (lo.resolve_right (not_not.mpr p)) z g').trans free
    exact (no_value p _ g').trans free
  exact (a.dead hn g' p _).trans (le.trans (total_surplus hn (m.spec k).lane
    (pop s g) (m.spec k).floor (loss s g (g.used \ F)) (pop s g') (m.spec k).d
    srcOk (fun _ hr => a.proper hr) (fun _ hr => q.changed ok hk hr)))

theorem Reply.drop (q : Reply g g' F m out) (ok : Valid s g m) (hc : ∀ r ∈ s.rows, 0 ≤ c r)
    (pay : ∀ k ∈ m.live, CanPay s g (g.used \ F) (m.spec k) c (out k)) :
    (∑ i ∈ g.used \ F, bid s g m c i) + potential s g' (m.next (g.used \ F)) c ≤
      potential s g m c := by
  have t := separated_sum ok (fun k hk => q.pays ok hc hk (pay k hk))
    (fun _ hr n => surplus_nn (q.untouched ok hr n) (hc _ hr))
  rw [total_extra] at t
  simp only [tab,Finset.sum_sub_distrib, Finset.sum_add_distrib] at t
  simp only [bid,potential,Family.next,Finset.sum_add_distrib, Finset.sum_filter]
  rw [Finset.sum_comm (s:=g.used \ F) (t:=m.live)]
  linarith

/-- One plan against all external realizations of the full insertion.
In particular the adjusted price is fixed before seeing the graph cut. -/
theorem transaction (ok : Valid s g m) (hc : ∀ r ∈ s.rows, 0 ≤ c r) (F : Finset I) :
    ∃ p : M → Instruction, (∀ k ∈ m.live, Order g F (m.spec k) (p k)) ∧
      ∀ (g' : LiveSet V I) (out : M → Outcome), Reply g g' F m out →
        (∀ k ∈ m.live, fits (p k) (out k)) →
        Valid s g' (m.next (g.used \ F)) ∧
        (∑ i ∈ g.used \ F, bid s g m c i) + potential s g' (m.next (g.used \ F)) c ≤
          potential s g m c := by
  classical
  have h (k : M) : ∃ p : Instruction, k ∈ m.live →
      Order g F (m.spec k) p ∧ ∀ o, fits p o → CanPay s g (g.used \ F) (m.spec k) c o := by
    by_cases hk : k ∈ m.live
    · obtain ⟨p,h⟩ := (ok.mode k hk).request hc F
      exact ⟨p,fun _ => h⟩
    exact ⟨.none,fun h => (hk h).elim⟩
  choose p hp using h
  exact ⟨p,fun k hk => (hp k hk).1,fun _ _ q t =>
    ⟨q.next ok,q.drop ok hc (fun k hk => (hp k hk).2 _ (t k hk))⟩⟩

end ST
