import BOne.OneTile
import BOne.SumGrid

/-! A signed dot product with a rectangular tensor-power output.
The entire rectangular output is never allocated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8900
set_option synthInstance.maxSize 12288
namespace BOne.Tile
open Word3 Word3.Ram Word3.Stream BOne.Arrays
variable {X A U : Type} [Fintype A] [Fintype U] [Nonempty A] [Nonempty U]
    {C : Context X} {a c : X → ℕ} {r : ℕ} (M : U → A → ℤ)
    {f : (x : X) → (Fin (a x+c x) → A) → ℤ}
    {g : (x : X) → (Fin (a x+c x) → U) → ℤ}
    {z : (x : X) → Fin (a x) → U}

def capacity (r : ℕ) (c : X → ℕ) (x : X) :=
  7*r^c x
def price (A U : Type) [Fintype A] [Fintype U] (r : ℕ) (a c : X → ℕ) (x : X) :=
  Fintype.card U ^ a x * (Fintype.card A ^ (a x+c x) + r^c x)

theorem paid_dot (ha : Fintype.card A ≤ r) (hu : Fintype.card U ≤ r)
    (w : Width C a) (l : Width C c)
    (b : Access C (fun x => a x+c x) f) (p : Access C (fun x => a x+c x) g) :
    Scalar C (capacity r c) (price A U r a c)
      (fun x => dot M (a x) (c x) (f x) (g x)) := by
  have jobs : Items C a (tileSpace A r c) (tileTime A U r a c) (A:=U)
      (N:=fun _ => 1) (fun x z _ => localDot M (f x) (g x) z) := by
    intro Y E π e i hi
    exact one M ha hu (w.pull e) (l.pull e) hi (b.pull e) (p.pull e)
  have cmd := jobs.bound (Fintype.equivFin U) Fintype.card_pos w (.const C 1)
    (fun x => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
    (fun x => (Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..)))
    (fun _ => Nat.add_pos_right _ (Nat.add_pos_right _ (Nat.succ_pos _)))
  have hr : 0 < r := Fintype.card_pos.trans_le ha
  refine (cmd.factor (L:=price A U r a c) 3 ?_).enlarge ?_ (fun _ => le_rfl)
  · intro x
    rw [price,Nat.mul_left_comm 3]
    apply Nat.mul_le_mul_left
    have := Nat.pow_le_pow_left hu (c x)
    have : 0 < r^c x := Nat.pow_pos hr
    unfold tileTime
    omega
  · intro x
    dsimp only [capacity,sumSpace,Iter.area,tileSpace]
    have := Nat.pow_le_pow_left ha (c x)
    have : 0 < r^c x := Nat.pow_pos hr
    omega

end BOne.Tile
