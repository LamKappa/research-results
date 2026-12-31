import BOne.VectorPad

/-! An arbitrary rectangular integer transform. Both compact
inputs and the compact output are addressed in their own alphabets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace BOne.Arrays
open Word3 Word3.Ram Word3.Kron Word3.IntegerTable Word3.Denom
variable {X A U : Type} [Fintype A] [Fintype U] [Nonempty A]
    {r t : ℕ} {C : Context X} {d : X → ℕ}
    {v : (x : X) → (Fin (d x) → A) → ℤ}
    (M : U → A → ℤ) (p : A ↪ Fin r) (q : U ↪ Fin r)

def rectSpace (r t : ℕ) (d : X → ℕ) (x : X) := t^d x + Mix.twice r d x

theorem rect (eu : U ≃ Fin t) (ht : 0 < t)
    (w : Width C d) (h : Access C d v)
    (p : A ↪ Fin r) (q : U ↪ Fin r) :
    Made C eu d (rectSpace r t d) (Mix.axis r d) (fun x => Stream.axisSum M (v x)) := by
  have hr : 0 < r := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact Nat.zero_lt_of_lt (p a).isLt
  have t₁ : t ≤ r := (Fintype.card_fin t).symm.le.trans
    ((Fintype.card_congr eu).symm.le.trans
      ((Fintype.card_le_of_injective _ q.injective).trans_eq (Fintype.card_fin r)))
  have cmd := Mix.apply_grid (Stream.rectangle p q M) hr w (h.pad w p)
  refine ⟨fun _ => Nat.le_add_right ..,?_,?_⟩
  · obtain ⟨k,hk⟩ := cmd.word
    refine ⟨k,fun x j => ?_⟩
    dsimp only
    rw [←unpadded p q M]
    exact hk x _
  · refine Can.factor (T:=fun x => r^d x + t^d x) ?_ 2 ?_
    · refine cmd.consume hr w (W:=fun x => t^d x) (L:=fun x => t^d x)
        (g:=grid eu (d:=d) (fun x => Stream.axisSum M (v x))) (w.capacity _) ?_
      intro Y E π e a
      have out : Access E (d ∘ π) (fun y => Stream.axisSum M (v (π y))) :=
        (a.select q).equal fun _ _ => unpadded p q M _ _
      exact pointwise ((w.pull e).capacity _) (out.view eu ht (w.pull e))
    · intro x
      change r^d x + t^d x ≤ 2*r^d x
      rw [two_mul]
      exact Nat.add_le_add_left (Nat.pow_le_pow_left t₁ _) _

theorem rect_upper (eu : U ≃ Fin t) (ht : 0 < t)
    (w : Width C d) (h : Access C d v)
    (hp : Fintype.card A ≤ r) (hq : t ≤ r) :
    Made C eu d (fun x => 3*r^d x) (Mix.axis r d) (fun x => Stream.axisSum M (v x)) := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin r) by simpa using hp)
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card (Fin r) by rw [Fintype.card_congr eu];simpa using hq)
  refine (rect M eu ht w h p q).enlarge ?_ (fun _ => le_rfl)
  intro x
  unfold rectSpace Mix.twice
  have := Nat.pow_le_pow_left hq (d x)
  omega

end BOne.Arrays
