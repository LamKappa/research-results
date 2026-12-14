import RealT4.Refinement

noncomputable section
namespace RealT4.Machine.Phys

theorem gate_correct {M : ℕ} [Fmt X] [Fmt Y] (g : Gate X Y) (x : X) (hs : g.safe M x) :
    On M (gate g) (pack x) (pack (g.val x)) g.size := by
  induction g <;> simp only [gate,Gate.val,Gate.safe,Gate.size] at hs ⊢
  case arg => exact fun _ _ s h => retained s h
  case lit n => exact fun _ _ s _ => out_nat s hs
  case fst g ih => exact (ih hs).one (fun s w => retained s (first_at w))
  case snd g ih => exact (ih hs).one (fun s w => retained s (second_at w))
  case pair a b i j => exact (i hs.1).two (j hs.2) pair_ok
  case nat o a b i j =>
    apply (i hs.1).two (j hs.2.1)
    intro H p q s w z
    rw [val_nat w,val_nat z]
    exact out_nat s hs.2.2
  case diff a b i j =>
    apply (i hs.1).two (j hs.2)
    intro H p q s w z
    have hw : a.val x ≤ M := (Has.small ⟨_,w⟩ s)
    have hz : b.val x ≤ M := (Has.small ⟨_,z⟩ s)
    rw [val_nat w,val_nat z]
    exact out_int s (by omega)
  case mag a i =>
    apply (i hs).one
    intro H p s w
    rw [val_int w]
    exact out_nat s (Has.small ⟨_,w⟩ s)
  case neg a i =>
    apply (i hs).one
    intro H p s w
    rw [val_int w]
    exact out_bool s _
  case eqn a b i j =>
    apply (i hs.1).two (j hs.2)
    intro H p q s w z
    rw [val_nat w,val_nat z]
    exact out_bool s _
  case ltn a b i j =>
    apply (i hs.1).two (j hs.2)
    intro H p q s w z
    rw [val_nat w,val_nat z]
    exact out_bool s _
  case add a b i j =>
    apply (i hs.1).two (j hs.2)
    intro H p q s w z
    rw [val_real w,val_real z]
    exact out_real s _
  case sub a b i j =>
    apply (i hs.1).two (j hs.2)
    intro H p q s w z
    rw [val_real w,val_real z]
    exact out_real s _
  case lt a b i j =>
    apply (i hs.1).two (j hs.2)
    intro H p q s w z
    rw [val_real w,val_real z]
    exact out_bool s _
  case branch g a b i j k =>
    by_cases he : g.val x=true
    · simp only [he,ite_true] at hs ⊢
      apply On.cond (w:=g.val x) (i hs.1) (m:=a.size) _ (by omega)
      simpa [he] using j hs.2
    · simp only [he] at hs ⊢
      apply On.cond (w:=g.val x) (i hs.1) (m:=b.size) _ (by omega)
      simpa [he] using k hs.2
  case empty => exact fun _ _ s _ => out_nil s
  case tip a i => exact (i hs).one tip_ok
  case node a b i j => exact (i hs.1).two (j hs.2) pair_ok
  case left a i => exact (i hs).one (child_left (t:=a.val x))
  case right a i => exact (i hs).one (child_right (t:=a.val x))
  case get a b i j => exact (i hs.1).two (j hs.2) (child_get (t:=a.val x) (z:=b.val x))
  case nil => exact fun _ _ s _ => out_nil s
  case cons a b i j => exact (i hs.1).two (j hs.2) pair_ok
  case isNil a i => exact (i hs).one (list_nil (l:=a.val x))
  case head a b i j => exact (i hs.1).two (j hs.2) (list_head (l:=a.val x) (z:=b.val x))
  case tail a i => exact (i hs).one (list_tail (l:=a.val x))

end RealT4.Machine.Phys
