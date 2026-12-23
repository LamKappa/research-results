import StaticCore.BitIndex
namespace OnlineRTSP.Bit
open Stack
variable {I : Type} {n : I → Nat} {s : I → Expr}
theorem sub_width {A : Type} [Codec A] {l v : List A} (e : l.Sublist v) : width l ≤ width v := by
  induction e with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [width_cons];omega
  | cons_cons _ _ ih => rw [width_cons,width_cons];omega

theorem width_small (a : Nat) : width a ≤ 4*a+5 := by
  have b := (width_nat a).2;unfold digits at b
  have := Nat.log2_le_self a;omega

theorem any_test {A X : Type} (p : A → Bool) (f : A → X) (l : List A) :
    (!((l.filter p).map f).isEmpty) = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [List.any_cons,e] at ih ⊢ <;> exact ih

theorem Display.any {A : I → Type} {l : ∀ i, List (A i)} {X : Type} [Codec X] {f : ∀ i, A i → X}
    (h : Display n s l f) (p : ∀ i, A i → Bool)
    (go : ∀ {z : Visit l → Expr},
      Ready (fun j => n j.i) z (fun j => f j.i j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => p j.i j.a)) :
    Ready n s (fun i => (l i).any (p i)) :=
  (h.select p go).values.isEmpty.not.same (fun _ => any_test ..)

end OnlineRTSP.Bit
