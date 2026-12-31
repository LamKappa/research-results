import BOne.SumGrid
import BOne.BatchPaid

/-! Every rank prefix is visited. Combined time has no multiplicative
query-by-frequency factor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
namespace BOne.Prefix
open Word3 Word3.Ram Word3.Kron Word3.IntegerTable BOne.Arrays
variable {X A U F D : Type} [Fintype A] [Nonempty A] [Fintype U]
  [Fintype F] [Nonempty F] [Fintype D] [Nonempty D]
  {r : ℕ} {C : Context X} {a b d N : X → ℕ} (S : Square A U A r) (Q : D → F → ℤ)
  {t : (x : X) → Index r (a x)}
  {u v : (x : X) → (Fin (d x) → F) → (Fin (a x+b x) → A) → ℤ}
  {o : (x : X) → Fin (N x) → Fin (a x+b x) → U}
  {z : (x : X) → Fin (N x) → Fin (d x) → D}

def loaded (F : Type) [Fintype F] (r : ℕ) (a b d N : X → ℕ) (x : X) :=
  r^a x * (N x+volume F r b d x)

def buffers (F : Type) [Fintype F] (r : ℕ) (b d N : X → ℕ) (x : X) :=
  3*N x+13*volume F r b d x

theorem pieces (hr : 0 < r) (q : Fintype.card D ≤ Fintype.card F)
    (n : NatFast C N) (w : Width C a) (l : Width C b) (p : Width C d)
    (h : BiRead C d (fun x => a x+b x) u) (g : BiRead C d (fun x => a x+b x) v)
    (ho : AtSeries C N (fun x => a x+b x) o) (hz : AtSeries C N d z)
    (cap : ∀ x, Fintype.card A ^ (a x+b x) ≤ r^b x) :
    Paid C (buffers F r b d N) (loaded F r a b d N) (M:=N)
      (fun x i => ∑ j : Index r (a x), piece S Q j (u x) (v x) (o x i) (z x i)) := by
  have jobs : Items C a (batchSpace F r b d N) (batchCost F r b d N)
      (A:=Fin r) (N:=N) (fun x j i => piece S Q j (u x) (v x) (o x i) (z x i)) := by
    intro Y E π e j hj
    exact piece_run S Q hr q (e.nat n) (w.pull e) (l.pull e) (p.pull e)
      (h.pull e) (g.pull e) (ho.pull e) (hz.pull e) (fun _ => cap _) hj
  have pos (x : X) : 0 < batchCost F r b d N x :=
    Nat.add_pos_right _ (Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.pow_pos hr) (Nat.pow_pos Fintype.card_pos)))
  have t₁ := jobs.bound (Equiv.refl _) hr w n (fun _ => Nat.le_add_right ..)
    (fun _ => Nat.le_add_right ..) pos
  refine (t₁.factor (L:=loaded F r a b d N) 2 ?_).enlarge ?_ (fun _ => le_rfl)
  · intro x
    unfold loaded batchCost
    rw [Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro x
    unfold sumSpace Iter.area batchSpace buffers
    omega

end BOne.Prefix
