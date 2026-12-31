import BOne.Bank

/-! Assemble all rows using one finite body. Its word bound is
uniform, including rows with no live data or no nonzero values. -/
set_option autoImplicit false
set_option maxHeartbeats 710000
namespace BOne.Arrays
open Word3 Word3.Ram Word3.Ram.Counter
variable {X A B : Type} [Fintype A] {r s k : ℕ} {C : Context X} {a b V : X → ℕ}
  {ea : A ≃ Fin r} {eb : B ≃ Fin s}
  {v : (x : X) → (Fin (a x) → A) → (Fin (b x) → B) → ℤ}

def GridRows (C : Context X) (eb : B ≃ Fin s) (a b V : X → ℕ) (k : ℕ)
    (v : (x : X) → (Fin (a x) → A) → (Fin (b x) → B) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ i : (y : Y) → Fin (a (π y)) → A, Series E (N:=a ∘ π) i →
      Made E eb (b ∘ π) (fun y => k*V (π y)) (V ∘ π) (fun y => v (π y) (i y))

theorem GridRows.bound (h : GridRows C eb a b V k v) (ea : A ≃ Fin r)
    (hr : 0 < r) (w : Width C a) : Modest C (rowGrid ea eb v) := by
  let N := fun x => r^a x
  let z := fun (_ : X) (_ : ℕ) => (0:ℤ)
  have e := down C N z C.first le_rfl
  have i := index (w.capacity r).word z C.first le_rfl
  obtain ⟨k,hk⟩ := (h e _ (unpack ea hr (w.pull e) Sigma.snd i)).word
  exact ⟨k,fun x j _ => hk ⟨x,j⟩ _⟩

theorem build (ea : A ≃ Fin r) (hr : 0 < r) (hs : 0 < s)
    (w : Width C a) (l : Width C b) (h : ∀ x, s^b x ≤ V x)
    (row : GridRows C eb a b V k v) : Bank C ea eb a b V k v := by
  refine ⟨h,row.bound ea hr w,?_⟩
  have p : Rows C (fun x => k*V x) V (rowGrid ea eb v) := by
    intro Y E π e j hj
    exact (row e _ (unpack ea hr (w.pull e) j hj)).code
  have cmd := tile (w.capacity r) (l.capacity s) p
  refine (cmd.factor (L:=span r a V) 2 ?_).enlarge ?_ (fun _ => le_rfl)
  · intro x
    unfold span
    rw [Nat.mul_left_comm 2]
    have hp : 0 < V x := (Nat.pow_pos hs).trans_le (h x)
    exact Nat.mul_le_mul_left _ (by omega)
  · intro x
    unfold Sweep.amount panel span
    have h₁ := Nat.mul_le_mul_left (r^a x) (h x)
    have h₂ : k*V x ≤ k*(r^a x*V x) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos hr))
    rw [Nat.succ_mul]
    exact (Nat.add_le_add h₁ h₂).trans_eq (Nat.add_comm ..)

end BOne.Arrays
