import RP.SF165.Rate.Graph.Roles
import RP.SF165.Rate.Graph.Augment

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E}
  {Z : Zone G h} {r : Bool} {S : Finset V} {f : Bool → E}

def Order (Z : Zone G h) (f : Bool → E) := ∀ r, f r ∈ Z.ports r

def give (h i e : E) : ℤ := if e=h then 3 else if e=i then 2 else 1

def load (Z : Zone G h) (f : Bool → E) (r : Bool) (S : Finset V) :=
  ∑ i ∈ Z.attached r S, give h (f r) i

def supply (Z : Zone G h) (f : Bool → E) (x : V) :=
  (∑ i ∈ Z.ports false,if Z.tip false i=x then give h (f false) i else 0) -
  ∑ i ∈ Z.ports true,if Z.tip true i=x then give h (f true) i else 0

theorem supply_set (Z : Zone G h) (f : Bool → E) (S : Finset V) :
    ∑ x ∈ S, Z.supply f x = Z.load f false S - Z.load f true S := by
  unfold supply load attached
  rw [sum_sub_distrib]
  congr 1 <;> rw [sum_comm] <;> simp only [sum_ite_eq,sum_filter]

theorem order_exists (Z : Zone G h) : ∃ f,Z.Order f := by
  have h (r : Bool) : (Z.ports r).Nonempty := by
    have hn := Z.port_count r
    apply card_pos.mp; omega
  exact ⟨fun r => (h r).choose,fun r => (h r).choose_spec⟩

theorem Order.assign (hf : Z.Order f) (he : e ∈ Z.ports r) :
    Z.Order (Function.update f r e) := by
  intro s
  by_cases h : s=r
  · subst s; simpa using he
  rw [Function.update_of_ne h]
  exact hf _

theorem supply_three (c : Code G v) (hf : Z.Order f) (r : Bool) :
    ∑ e ∈ Z.ports r, give h (f r) e = 3 := by
  by_cases he : f r = h
  · rw [port_h (he ▸ hf r),sum_singleton]; simp [give]
  obtain ⟨j,hj,hl,hs⟩ := port_partner c (hf r) he
  rw [hl,sum_pair hj]
  simp [give,he,(c.buddy_sep hs).2.1,Ne.symm hj]

theorem Half.load_eq (hp : Z.Half r S e) (f : Bool → E) :
    Z.load f r S = if e=f r then 2 else 1 := by
  rw [load,hp.2.2,sum_singleton,give,ite_eq_right hp.2.1]

theorem Half.bounds (hp : Z.Half r S e) (f : Bool → E) :
    1 ≤ Z.load f r S ∧ Z.load f r S ≤ 2 := by
  rw [hp.load_eq]
  split <;> omega

theorem empty_load (he : Z.attached r S = ∅) (f : Bool → E) :
    Z.load f r S = 0 := by rw [load,he,sum_empty]

theorem full_load (c : Code G v) (hf : Z.Order f) (he : Z.attached r S = Z.ports r) :
    Z.load f r S = 3 := by rw [load,he,supply_three c hf]

theorem load_bound (c : Code G v) (hf : Z.Order f) (r : Bool) (S : Finset V) :
    0 ≤ Z.load f r S ∧ Z.load f r S ≤ 3 := by
  rcases Z.port_cases r S with he|he|⟨e,he⟩
  · rw [empty_load he];omega
  · rw [full_load c hf he];omega
  have h := he.bounds f
  omega

theorem load_inside (Z : Zone G h) (c : Code G v) (f : Bool → E) (r : Bool) (S : Finset V) :
    Z.load f r (Z.nodes ∩ S) = Z.load f r S := by
  have he : Z.attached r (Z.nodes ∩ S) = Z.attached r S := by
    ext i
    by_cases hh : i ∈ Z.ports r
    · simp [hh,Z.tip_in c hh]
    simp [hh]
  rw [load,he]
  rfl

end
end R65.Rate.Graph.Zone
