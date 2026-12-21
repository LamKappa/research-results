import Word3.ArrayPower

/-! Explicit factors realizing the six-index format. Every scalar of
the auxiliary table may be chosen independently. The three ordinary
linear maps receive only their indicated subset of the labels. -/
noncomputable section
namespace Word3.Format
open OAI.LinearAlgebra.MatrixExponent.Spectral
open scoped Classical
variable {F Y S : Type} [Field F] [Fintype Y] [Fintype S]

def combine {S T : Type} (a : Sites → S → S) (b : Sites → T → T) :
    Sites → S × T → S × T := fun j p => (a j p.1, b j p.2)

theorem combine_mul {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (F : Type) [Field F] (a : Sites → S → S) (b : Sites → T → T) :
    Tensor.signals F (combine a b) = Tensor.signals F a * Tensor.signals F b :=
  Tensor.signals_mul a b

theorem recognize [DecidableEq S] (f : (Fin 3 → Y) → F) (view : Sites → S → S)
    (v : Fin 3 → Y → S → F) (u : S → F)
    (h : ∀ x, f x = ∑ a : S, (∏ i, v i (x i) (view (main i) a)) * u (view aux a)) :
    Tensor.pad Unit (Tensor.array f) ≤ Tensor.signals F view := by
  let B := Raw.ofTable (fun _ => Y) f
  let w : (s : Sites) → (Raw.pad Unit B).leg s → S → F :=
    Sum.rec v (fun _ _ => u)
  refine ⟨w, fun x => ?_⟩
  rw [Raw.pad_coeff]
  let y : Fin 3 → Y := fun i => x (main i)
  change B.coeff y = ∑ a : S, ∏ s, ∑ b : S,
      w s (x s) b * (if b = view s a then (1:F) else 0)
  rw [show B.coeff y = f y from Raw.coeff_ofTable _ _ _, h]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq',Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  rfl

structure Size where
  ac : ℕ
  ab : ℕ
  cb : ℕ
  a : ℕ
  c : ℕ
  b : ℕ

structure Fits (w : Size) (m e : ℕ) : Prop where
  ac : w.ac ≤ 2^(15160*m+e)
  ab : w.ab ≤ 2^(11408*m+e)
  cb : w.cb ≤ 2^(10618*m+e)
  a : w.a ≤ 2^(4444*m+e)
  c : w.c ≤ 2^(24838*m+e)
  b : w.b ≤ 2^(19604*m+e)

abbrev Index (w : Size) := (((((Fin w.ac × Fin w.ab) × Fin w.cb) × Fin w.a) × Fin w.c) × Fin w.b)

def view (w : Size) : Sites → Index w → Index w :=
  combine (combine (combine (combine (combine (Raw.port (three 0 1))
    (Raw.port (three 0 2))) (Raw.port (three 1 2))) (Raw.port (two 0))) (Raw.port (two 1)))
    (Raw.port (two 2))

theorem both {A B C D : Tensor F Sites} (h : A ≤ B) (k : C ≤ D) : A*C ≤ B*D :=
  (show A*C ≤ A*D from Tensor.mul_le_mul_left _ _ A k).trans
    (by rw [mul_comm A, mul_comm B]; exact Tensor.mul_le_mul_left _ _ _ h)

theorem fits_view {w : Size} {m e : ℕ} (h : Fits w m e) :
    Tensor.signals F (view w) ≤ resources F m e := by
  simp only [view, combine_mul, resources]
  exact both (both (both (both (both
    (shared_le F _ (Finset.insert_nonempty _ _) h.ac)
    (shared_le F _ (Finset.insert_nonempty _ _) h.ab))
    (shared_le F _ (Finset.insert_nonempty _ _) h.cb))
    (shared_le F _ (Finset.insert_nonempty _ _) h.a))
    (shared_le F _ (Finset.insert_nonempty _ _) h.c))
    (shared_le F _ (Finset.insert_nonempty _ _) h.b)

end Word3.Format
