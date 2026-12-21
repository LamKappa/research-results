import Word3.QuickFold

set_option autoImplicit false
namespace Word3.Ram
open Counter
variable {X Y : Type} {C : Context X} {N r : X → ℕ}

theorem NatFast.power (r' : NatFast C r) (len : NatFast C N) (ht : Tiny C.n N)
    (h : Bound C.n fun x => r x ^ N x) : NatFast C (fun x => r x ^ N x) := by
  obtain ⟨k,hk⟩ := h
  let U := fun x j => r x ^ (N x-j)
  have hold : Held C.n N (fun x i => (U x i : ℤ)) := by
    apply Counter.Held.of_nat k
    intro x i _
    unfold U
    by_cases hr : r x = 0
    · rw [hr]
      by_cases eq : N x - i = 0
      · rw [eq,pow_zero]; exact Nat.one_le_pow _ _ (by omega)
      · rw [zero_pow eq];exact Nat.zero_le _
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr) (Nat.sub_le _ _)).trans (hk x)
  have final : NatFast C (fun x => U x 0) := by
    apply NatFast.fold (U:=U) len ht hold
    · exact (NatFast.const _ 1).change fun x => by simp [U]
    · intro a ha
      have ac : NatFast (env C N (fun x i => (U x i:ℤ)) a ha) (fun y => U y.1 (y.2.val+1)) :=
        acc hold a ha
      apply (ac.mul ((down C N _ a ha).nat r')).change
      intro y
      unfold U
      rw [←pow_succ,show N y.1-(y.2.val+1)+1=N y.1-y.2.val by omega]
  simpa [U] using final

theorem NatFast.digit (x : NatFast C r) (b : ℕ) (hb : 0 < b) (len : NatFast C N)
    (ht : Tiny C.n N) (h : Bound C.n fun i => b ^ N i) :
    NatFast C (fun i => r i / b^N i % b) :=
  (x.div ((NatFast.const C b).power len ht h)).mod (NatFast.const C b) (fun _ => hb)

theorem NatFast.pow_below {d : X → ℕ} (a : NatFast C r) (j : NatFast C d)
    (ht : Tiny C.n N) (h : Bound C.n fun i => r i ^ N i)
    (hp : ∀ x, 0 < r x) (hj : ∀ x, d x ≤ N x) :
    NatFast C (fun x => r x ^ d x) :=
  a.power j (ht.of_le hj) (h.of_le fun x => Nat.pow_le_pow_right (hp x) (hj x))

def ReadEach (C : Context X) (N : X → ℕ) (v : (x : X) → Fin (N x) → ℕ) : Prop :=
  ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      NatFast E (fun y => v (π y) (j y))

theorem ReadEach.word {v : (x : X) → Fin (N x) → ℕ}
    (h : ReadEach C N v) (len : NatFast C N) :
    ∃ k, ∀ x i, v x i ≤ (C.n x+2)^k := by
  let V := fun (_ : X) (_ : ℕ) => (0:ℤ)
  obtain ⟨k,hk⟩ := (h (down C N V C.first le_rfl) Sigma.snd
    (index len.word V C.first le_rfl)).word
  exact ⟨k,fun x i => hk ⟨x,i⟩⟩

end Word3.Ram
