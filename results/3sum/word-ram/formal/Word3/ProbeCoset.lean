import Word3.ProbeDigits

/-! Binary coordinates of the direct cosets and the shifted provider label. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset

variable {n j k : ℕ} (h : j ≤ n)

@[simp] theorem front_splice (s : Binary (n-j)) (u : Binary j) : front h (splice h s u) = u := by
  funext i
  simp [front,splice,i.isLt]

@[simp] theorem back_splice (s : Binary (n-j)) (u : Binary j) : back h (splice h s u) = s := by
  funext i
  simp [back,splice]

@[simp] theorem splice_parts (ξ : Binary n) : splice h (back h ξ) (front h ξ) = ξ := by
  funext i
  unfold splice
  split
  · rfl
  · unfold back
    exact congrArg ξ (Fin.ext (by dsimp; omega))

def directEquiv : Binary n ≃ Binary (n-j) × Binary j where
  toFun ξ := (back h ξ,front h ξ)
  invFun x := splice h x.1 x.2
  left_inv ξ := splice_parts h ξ
  right_inv _ := Prod.ext (back_splice h _ _) (front_splice h _ _)

theorem bit_twice (x : ZMod 2) : x+x=0 := by revert x; decide +kernel

@[simp] theorem twice (x : Binary n) : x+x=0 := funext fun i => bit_twice (x i)

theorem neg_name (x : Binary n) : -x=x := neg_eq_of_add_eq_zero_left (twice x)

theorem splice_add (s : Binary (n-j)) (u v : Binary j) :
    splice h s (u+v) = splice h s u + flip h v := by
  funext i
  unfold flip splice
  rw [Pi.add_apply]
  split <;> simp

theorem splice_inj (s : Binary (n-j)) : Function.Injective (splice h s) := by
  intro u v e
  simpa only [front_splice] using congrArg (front h) e

theorem flip_inj : Function.Injective (flip h) := splice_inj h 0

@[simp] theorem flip_zero : flip h 0 = 0 := by
  funext i
  unfold flip splice
  split <;> rfl

def moves := (univ.erase (0:Binary j)).image (flip h)

@[simp] theorem zero_notMem_moves : 0 ∉ moves h := by
  intro he
  obtain ⟨v,hv,eq⟩ := mem_image.mp he
  exact (mem_erase.mp hv).1 (flip_inj h (eq.trans (flip_zero h).symm))

theorem moves_count : (moves h).card + 1 = 2^j := by
  rw [moves,card_image_of_injective _ (flip_inj h),card_erase_add_one (mem_univ _),
    card_univ,binary_card]

theorem moves_zero (h : 0 ≤ n) : moves h = ∅ := by
  have he := moves_count h
  rw [card_eq_zero.symm]
  omega

theorem splice_change (s : Binary (n-j)) (u v : Binary j) :
    splice h s u + flip h (v+u) = splice h s v := by
  rw [←splice_add,add_left_comm,twice,add_zero]

theorem displacement_mem (s : Binary (n-j)) (u v : Binary j) (hne : v ≠ u) :
    splice h s u + splice h s v ∈ moves h := by
  have hn : v+u ≠ 0 := fun e => hne (by
    have hh := congrArg (· + u) e
    simpa [add_assoc] using hh)
  exact mem_image.mpr ⟨v+u,mem_erase.mpr ⟨hn,mem_univ _⟩,by
    rw [←splice_change h s u v,←add_assoc,twice,zero_add]⟩

theorem move_parts (ξ : Binary n) (g : Binary n) (hg : g ∈ moves h) :
    back h (ξ+g) = back h ξ ∧ front h (ξ+g) ≠ front h ξ := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hg
  have he : ξ + flip h v = splice h (back h ξ) (front h ξ + v) := by
    rw [splice_add,splice_parts]
  rw [he,front_splice,back_splice]
  exact ⟨rfl,fun h0 => (mem_erase.mp hv).1 (add_left_cancel
    (show front h ξ + v = front h ξ + 0 by rw [add_zero,h0]))⟩

theorem moved_name (ξ : Binary n) (g : Binary n) (hg : g ∈ moves h) :
    splice h (back h ξ) (front h (ξ+g)) = ξ+g := by
  simpa only [(move_parts h ξ g hg).1] using splice_parts h (ξ+g)

theorem shift_at {I : Type} (R : Rows I n k) (s : Binary (n-j)) (u v : Binary j)
    (q : I → Label k) :
    q + shift R h s u - shift R h s v = q + action R (splice h s u + splice h s v) := by
  unfold shift
  rw [sub_eq_add_neg,←map_neg,neg_name,map_add,add_assoc]

theorem shift_move {I : Type} (R : Rows I n k) (ξ : Binary n)
    (g : Binary n) (hg : g ∈ moves h) (q : I → Label k) :
    q + shift R h (back h ξ) (front h ξ) - shift R h (back h ξ) (front h (ξ+g)) =
      q + action R g := by
  rw [shift_at,splice_parts,moved_name _ _ _ hg,←add_assoc,twice,zero_add]

end Word3.Probe
