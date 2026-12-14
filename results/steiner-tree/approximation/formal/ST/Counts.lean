import ST.Rewire
/-! Count users by ID even when some protections are shared. -/
namespace ST
open KSum Deal
variable {I R M V : Type} [DecidableEq I] {g g' : LiveSet V I} {s : Sheet V R}
    {D F : Finset I} {u : Mode I R} {m : Family I R M} {r : R} {o : Outcome}

def tick (D : Finset I) (i : I) : ℕ := if i ∈ D then 1 else 0

theorem roles_sum {A : Type} [AddCommMonoid A] (h : Role → A) :
    ∑ r ∈ roles, h r = h .a + h .b + h .c + h .e := by
  simp [roles,add_assoc]

omit [DecidableEq I] in
theorem card_filter (D : Finset I) (f : I → Prop) [DecidablePred f] :
    (D.filter f).card = ∑ i ∈ D, if f i then 1 else 0 := by
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem sum_keys (h : Function.Injective u.id) (D : Finset I) :
    (D ∩ u.keys).card =
      tick D (u.id .a) + tick D (u.id .b) + tick D (u.id .c) + tick D (u.id .e) := by
  have eq : D ∩ u.keys = u.keys.filter (· ∈ D) := by ext;simp [and_comm]
  rw [eq,card_filter,Mode.keys,Finset.sum_image h.injOn,roles_sum]
  rfl

theorem flags_count (h : Function.Injective u.id) (D : Finset I) :
    (u.flags D).count = (D ∩ u.keys).card := by
  rw [sum_keys h]
  simp [Flags.count,Mode.flags,tick,Bool.toNat]

theorem mem_cut {i : I} {t : Finset I} (h : i∈t) :
    i ∈ t \ F ↔ i∉F := by simp [h]

namespace Mode

def involved : Lane → Role → Bool
  | .p,.a | .p,.b | .q,.a | .l,.a | .l,.b | .l,.c | .r,.a | .r,.e | .x,.c | .u,.e => true
  | _,_ => false

omit [DecidableEq I] in
theorem Shape.use (a : Shape g u) {j : Lane} (p : Mask j (s.ink r) g u)
    (x : Role) : u.id x ∈ users s g r ↔ involved j x := by
  obtain ⟨hy,hz,hx,ho,hu,ex⟩ := p
  cases x with
  | a =>
    rw [mem_users,uses]
    change _ ∧ s.ink r (u.y g) ≠ s.ink r (u.z g) ↔ _
    rw [hy,hz]
    cases j <;> simp [involved,a.a]
  | b =>
    rw [mem_users,uses,a.by_,hy]
    change _ ∧ s.ink r (u.away g) ≠ _ ↔ _
    rw [ho]
    cases j <;> simp [involved,a.b]
  | c =>
    rw [mem_users,uses,a.cy,hy]
    change _ ∧ _ ≠ s.ink r (u.x g) ↔ _
    rw [hx]
    cases j <;> simp [involved,a.c]
  | e =>
    by_cases v : u.id .e ∈ g.used
    · rw [mem_users,uses,a.ez v,hz]
      change _ ∧ _ ≠ s.ink r (u.tip g) ↔ _
      rw [hu v]
      cases j <;> simp [involved,v]
    have k : j≠.r ∧ j≠.u := not_or.mp (mt ex v)
    cases j <;> first | exact (k.1 rfl).elim | exact (k.2 rfl).elim | simp [v,involved]

theorem Valid.count (a : Valid s g u) (hr : r ∈ u.area) :
    (users s g r ∩ u.keys).card = (u.lane r).core := by
  rw [sum_keys a.unique]
  simp only [tick,a.toShape.use (a.data _ hr)]
  cases u.lane r <;> decide

theorem Valid.proper (a : Valid s g u) (hr : r ∈ u.area) :
    (u.lane r).Proper (pop s g r) (u.floor r) := by
  have e := a.count hr
  rw [Lane.Proper,pop,←e]
  exact ⟨Finset.card_le_card Finset.inter_subset_left,a.positive r hr,
    (a.cover r hr).trans (Finset.card_le_card Finset.inter_subset_left),
    fun k => congrArg Finset.card (Finset.inter_eq_left.mpr (a.head _ hr k))⟩

theorem Valid.lost_count (a : Valid s g u) (hr : r ∈ u.area) (D : Finset I) :
    (users s g r ∩ D ∩ u.keys).card = (u.lane r).lost (u.flags D) := by
  rw [sum_keys a.unique]
  simp only [tick,Finset.mem_inter,a.toShape.use (a.data _ hr)]
  cases u.lane r <;> simp [involved,Lane.lost,flags,Bool.toNat]

end Mode

theorem Lane.after_plain (j : Lane) (r : Flags) : j.after r .plain = j.core - j.lost r := rfl

theorem LocalReply.after_plain (t : LocalReply g g' F u .plain)
    (sub : F ⊆ g.used) (ok : u.Valid s g) (hr : r ∈ u.area) :
    (users s g' r ∩ u.keys).card =
      (u.lane r).after (u.flags (g.used \ F)) .plain := by
  have e : users s g' r ∩ u.keys =
      (users s g r ∩ u.keys) \ (users s g r ∩ (g.used \ F) ∩ u.keys) := by
    ext i
    by_cases a : i ∈ u.keys
    · obtain ⟨k,h⟩ := t.plain a
      simp only [Finset.mem_inter,mem_users,Finset.mem_sdiff,uses,a,h,k,and_true]
      have fg : i ∈ F → i ∈ g.used := fun h => sub h
      grind
    simp [a]
  have h : users s g r ∩ (g.used \ F) ∩ u.keys ⊆ users s g r ∩ u.keys :=
    Finset.inter_subset_inter Finset.inter_subset_left (Finset.Subset.refl _)
  rw [e,Finset.card_sdiff_of_subset h,ok.count hr,ok.lost_count hr,Lane.after_plain]
end ST
