import BOne.CompactRun
import BOne.VectorPad

/-! A paid rank-prefix slice. Shortening is performed on the
unpadded input. Both shortened arrays, the two forward transforms,
the product and the final transform belong to one program. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace BOne.Prefix
open Word3 Word3.Ram Word3.Kron Word3.IntegerTable BOne.Arrays
variable {X A U : Type} [Fintype A] [Nonempty A] {r s : ℕ} {C : Context X}
   {a b : X → ℕ} (S : Square A U A r)
   {t : (x : X) → Index r (a x)} {v u : (x : X) → (Fin (a x + b x) → A) → ℤ}

def combined {i j : ℕ} (t : Index r i)
    (x y : (Fin (i+j) → A) → ℤ) : Vec r j :=
  contract S.left S.right S.out (slice S.left S.ia t x) (slice S.right S.ib t y)

omit [Nonempty A] in
theorem at_image {i j : ℕ} (t : Index r i)
    (x y : (Fin (i+j) → A) → ℤ) (z : Fin j → U) :
    combined S t x y (spread S.ic j z) = tailSum S t x y z := rfl

theorem can_run (ea : A ≃ Fin s) (hs : 0 < s) (hr : 0 < r)
    (w : Width C a) (l : Width C b) (z : Series C (N:=a) t)
    (h : Access C (fun x => a x+b x) v) (k : Access C (fun x => a x+b x) u)
    (cap : ∀ x, s^(a x+b x) ≤ r^b x) :
    Made C (Equiv.refl (Fin r)) b (fun x => 8*r^b x) (fun x => r^b x)
      (fun x => combined S (t x) (v x) (u x)) := by
  have left := compact_rank S.left S.ia ea hs w l z h
  have right := compact_rank S.right S.ib ea hs w l z k
  let i := fun x => s^b x
  let q := fun x => r^b x
  let g := fun x => grid (Equiv.refl (Fin r)) (d:=b)
    (fun x => combined S (t x) (v x) (u x)) x
  have sq : NatFast C (Mix.six r b) :=
    ((Mix.space_fast r l).add (Mix.space_fast r l)).add (Mix.space_fast r l)
  have bound (x : X) : i x ≤ q x :=
    (Nat.pow_le_pow_right hs (Nat.le_add_left _ (a x))).trans (cap x)
  have ls : Light C (d:=b) (fun x => slice S.left S.ia (t x) (v x)) := by
    obtain ⟨a,ha⟩ := left.word
    exact ⟨a,fun x => Denom.pad_bounded _ (ha x)⟩
  have rs : Light C (d:=b) (fun x => slice S.right S.ib (t x) (u x)) := by
    obtain ⟨a,ha⟩ := right.word
    exact ⟨a,fun x => Denom.pad_bounded _ (ha x)⟩
  refine ⟨fun _ => Nat.le_mul_of_pos_left _ (by decide),?_,?_⟩
  · have result := Mix.output S.out l ((Mix.output S.left l ls).mul (Mix.output S.right l rs))
    have eq (x : X) : combined S (t x) (v x) (u x) =
        tensor S.left S.right S.out (slice S.left S.ia (t x) (v x))
          (slice S.right S.ib (t x) (u x)) := (tensor_eq_contract ..).symm
    simp_rw [eq]
    exact result
  · let c := fun x => s^(a x+b x)
    have body : Can C (fun x => Mix.six r b x+i x+i x) (fun x => c x + (c x+q x))
        (N:=q) g := by
      refine left.consume hs l (W:=fun x => Mix.six r b x+i x)
        (L:=fun x => c x+q x) (g:=g) (sq.add (l.capacity s)) ?_
      intro Y E π e f
      refine (right.pull e).consume hs (l.pull e) (W:=Mix.six r b ∘ π) (L:=q ∘ π)
        (g:=fun y => g (π y)) (e.nat sq) ?_
      intro Z H ρ a' f'
      have wd := (l.pull e).pull a'
      exact (Mix.contraction S.left S.right S.out hr wd
        ((f.pull a').pad wd S.ia) (f'.pad wd S.ib)).code
    refine (body.factor (L:=q) 3 (fun x => by have : c x ≤ q x := cap x; omega)).enlarge
      ?_ (fun _ => le_rfl)
    intro x
    have t : i x ≤ r^b x := bound x
    unfold Mix.six Mix.twice
    omega

end BOne.Prefix
