import BOne.AllPieces
import BOne.BatchOrder

/-! End-to-end transform for a set of requested outputs of a
fixed tensor on a repeated alphabet, with a tail convolution. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8200
namespace BOne.Layer
open Word3 Word3.Ram Word3.Transform BOne.Arrays BOne.Prefix
variable {X A U F D : Type} [Fintype A] [Nonempty A] [Fintype U]
    [Fintype F] [Nonempty F] [AddCommGroup D] [Fintype D] [DecidableEq D]
    {k r : ℕ} {C : Context X} {a b d N : X → ℕ} {K : Kernel D F (·+·)}
    (S : Prefix.Matrix A U A k r) (Q : Integral K)
    {u v : (x : X) → (Fin (d x) → F) → (Fin ((a x+b x)*k) → A) → ℤ}
    {o : (x : X) → Fin (N x) → Fin ((a x+b x)*k) → U}
    {z : (x : X) → Fin (N x) → Fin (d x) → D}

def grouped {m d : X → ℕ} {k : ℕ}
    (v : (x : X) → (Fin (d x) → F) → (Fin (m x*k) → A) → ℤ)
    (x : X) (i : Fin (d x) → F) := input k (m x) (v x i)

omit [Nonempty A] [Fintype F] [Nonempty F] in
theorem regroup {m : X → ℕ} {k : ℕ}
    {v : (x : X) → (Fin (d x) → F) → (Fin (m x*k) → A) → ℤ}
    (h : BiRead C d (fun x => m x*k) v) : BiRead C d m (grouped (m:=m) (k:=k) v) := by
  intro Y E π e i j hi hj
  exact h e i _ hi (Series.flatten (m:=m ∘ π) hj)

theorem queries (hr : 0 < r) (q : Fintype.card D ≤ Fintype.card F)
    (n : NatFast C N) (w : Width C a) (l : Width C b) (p : Width C d)
    (h : BiRead C d (fun x => (a x+b x)*k) u)
    (g : BiRead C d (fun x => (a x+b x)*k) v)
    (ho : AtSeries C N (fun x => (a x+b x)*k) o) (hz : AtSeries C N d z)
    (cap : ∀ x, Fintype.card (Fin k → A) ^ (a x+b x) ≤ r^b x) :
    Paid C (buffers F r b d N) (loaded F r a b d N) (M:=N)
      (fun x i => ∑ η, runSum S (a x) (b x) (u x η) (v x η) (o x i) * Q.dec (z x i) η) := by
  have read : AtSeries C N (fun x => a x+b x)
      (fun x i => group k (a x+b x) U (o x i)) := by
    intro Y E π e j hj
    exact Series.chunks (d:=k) (m:=fun y => a (π y)+b (π y)) (ho e j hj)
  have parts := pieces S Q.toData hr q n w l p
    (regroup (k:=k) (m:=fun x => a x+b x) h)
    (regroup (k:=k) (m:=fun x => a x+b x) g) read hz cap
  exact parts.replace fun x i =>
    (interchange Q S (u x) (v x) (o x i) (z x i)).symm

end BOne.Layer
