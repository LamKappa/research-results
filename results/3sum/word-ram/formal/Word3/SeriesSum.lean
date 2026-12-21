import Word3.SeriesBlock

/-! Sums in a fixed finite group use a single accumulator. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Ram
open Counter
variable {X A : Type} {N : X → ℕ} {C : Context X}

def encode [Fintype A] (a : A) := (Fintype.equivFin A a).val

theorem code_inj (A : Type) [Fintype A] : Function.Injective (encode (A:=A)) :=
  fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)

theorem code_le [Fintype A] (a : A) : encode a ≤ Fintype.card A := (Fintype.equivFin A a).isLt.le

variable [AddCommMonoid A] {v : (x : X) → Fin (N x) → A}

def suffix (f : (x : X) → Fin (N x) → A) (x : X) (i : ℕ) :=
  ∑ j, if i ≤ j.val then f x j else 0

theorem suffix_step (f : (x : X) → Fin (N x) → A) (x : X) (i : Fin (N x)) :
    suffix f x i.val = suffix f x (i.val+1) + f x i := by
  let pulse := fun j => if j=i then f x i else 0
  have he : ∑ j, pulse j = f x i := by simp [pulse]
  calc
    _ = ∑ j : Fin (N x), ((if i.val+1 ≤ j.val then f x j else 0) + pulse j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : j=i
      · simp [e,pulse]
      · have h : j.val ≠ i.val := fun q => e (Fin.ext q)
        simp [pulse,e,show (i.val ≤ j.val) ↔ (i.val+1 ≤ j.val) by omega]
    _ = _ := by rw [Finset.sum_add_distrib,he];rfl

theorem Series.sum [Fintype A] (h : Series C v) (w : Width C N) :
    Static C (fun x => ∑ i, v x i) := by
  let U := fun x i => encode (suffix v x i)
  let V := fun x i => (U x i:ℤ)
  have hb : Held C.n N V := Counter.Held.of_nat (Fintype.card A)
    (fun _ _ _ => (code_le _).trans (fixed (size_two _) _))
  have t : NatFast C (fun x => U x 0) := by
    apply NatFast.fold (U:=U) w.read w.short.tiny hb
    · apply (NatFast.const C (encode (0:A))).change
      intro x
      have hz : suffix v x (N x) = 0 :=
        Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.not_le.mpr j.isLt)
      simp [U,hz]
    · intro a ha
      let E := env C N V a ha
      have ac : NatFast E (fun y => encode (suffix v y.1 (y.2.val+1))) := acc hb a ha
      have current : Static E (fun y => suffix v y.1 (y.2.val+1)) :=
        Static.decode _ (code_inj _) ac
      have t₁ := h.get (down C N V a ha) Sigma.snd (index w.read.word V a ha)
      apply ((current.pair t₁) (fun z => encode (z.1+z.2))).change
      intro y
      exact congrArg encode (suffix_step v y.1 y.2).symm
  apply Static.decode _ (code_inj _)
  simpa [U,suffix] using t

end Word3.Ram
