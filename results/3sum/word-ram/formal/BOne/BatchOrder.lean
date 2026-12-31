import BOne.IntegerLayer
import Word3.StreamRect

/-! The order of the computation within one rank-prefix batch.
The table passed to the tail transform has one row per OUTPUT SUFFIX.
A query is answered by a single row and a single tail address after
that transform. The map is a finite sum over entire input arrays. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Layer
open Word3 Word3.Transform Finset Prefix

variable {X Y Z C F : Type} [Fintype X] [Fintype Z]
  [AddCommGroup C] [DecidableEq C] [Fintype F]
  {a c k r s : ℕ} {A : Kernel C F (·+·)} (L : Integral A)
  (S : Prefix.Matrix X Y Z k r)
  (x : (Fin s → F) → (Fin ((a+c)*k) → X) → ℤ)
  (y : (Fin s → F) → (Fin ((a+c)*k) → Z) → ℤ)

def suffixRow (a c : ℕ) (x : (Fin s → F) → (Fin ((a+c)*k) → X) → ℤ)
    (y : (Fin s → F) → (Fin ((a+c)*k) → Z) → ℤ)
    (j : Kron.Index r a) (o : Fin c → Fin k → Y) (η : Fin s → F) :=
  tailSum S j (input k (a+c) (x η)) (input k (a+c) (y η)) o

def lookup (a c : ℕ) (x : (Fin s → F) → (Fin ((a+c)*k) → X) → ℤ)
    (y : (Fin s → F) → (Fin ((a+c)*k) → Z) → ℤ) (o : Fin ((a+c)*k) → Y)
    (t : Fin s → C) : ℤ :=
  let u := (Fin.appendEquiv a c).symm (group k (a+c) Y o)
  ∑ j : Kron.Index r a, lead S j u.1 *
     Stream.axisSum L.toData (suffixRow S a c x y j u.2) t

theorem interchange (o : Fin ((a+c)*k) → Y) (t : Fin s → C) :
    (∑ η, runSum S a c (x η) (y η) o * L.dec t η) =
    lookup L S a c x y o t := by
  unfold runSum lookup
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Stream.axisSum,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

variable [Fintype C]
/-- A RAM application of the tail inverse to a bank of suffix rows.
Headers and inputs are preconditions on a caller, not free construction. -/
theorem inverse_run {R f N u w b g p z : ℕ} {D : Ram.Device} {m : Ram.Store}
    (ea : F ≃ Fin (Fintype.card F)) (ec : C ≃ Fin (Fintype.card C))
    (pa : F ↪ Fin R) (pc : C ↪ Fin R)
    (rows : Fin f → (Fin s → F) → ℤ)
    (hN : 2 ≤ N) (hR : 1 < R) (hr : R^s ≤ N^w) (hF : f ≤ N^b)
    (hx : ∀ i j, (rows i j).natAbs ≤ N^u)
    (hl : Stream.Layout D.words g p p z (Fintype.card F) (Fintype.card F)
      (Fintype.card C) R s f)
    (hs : D.words ≤ D.limit)
    (hw : N^(Stream.rectSpec pa pc L.toData ea ec).width w b u u ≤ D.limit)
    (hc : Stream.Header R s f g p p z m) (ha : Stream.At ea rows m p) :
    let T := Stream.rectSpec pa pc L.toData ea ec
    T.program.size ≤ D.limit ∧
    ∃ n, Ram.Run D.input D.length D.words D.limit T.program m n (T.ticks s f) ∧
      T.ticks s f ≤ 196+90*s+f*(Stream.windowFactor R*((s+1)*R^s)) ∧
      Stream.At ec (fun i => Stream.axisSum L.toData (rows i)) n z ∧
      Stream.Header R s f g p p z n ∧
      Stream.Keeps g (R^s) z (f*(Fintype.card C)^s) m n :=
  Stream.rect_run pa pc L.toData ea ec rows hN hR hr hF hx hl hs hw hc ha

end BOne.Layer
