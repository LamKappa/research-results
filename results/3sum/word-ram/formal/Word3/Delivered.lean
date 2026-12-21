import Word3.Wiring

/-! A single fixed integral program specification per block. This lemma
uses the same matrices through every carry, offset, direct batch, tail
dimension and correction level. The cost of enumeration of the extra
terms is accounted separately. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
namespace Word3.Wiring
open Orbit Dims Blocks Contraction Transform Banks Post

abbrev Request (p k : ℕ) := Frame (TagSpace p k) (Head p k) (Leaf p k) (DirectEnd p k)
variable {p k d a : ℕ} [Fact p.Prime] {b : Fixed p k}
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup Y] [DecidableEq Y]
    [Fintype Y] [Fintype Z] {U : Kernel Y Z (· + ·)}
variable {P : Matrices p k a} {L : Serial p b}

omit [DecidableEq X] in
theorem merged_table (M : Banks.Map (digitKernel p k)) (V : Banks.Map U) (hP : Works L P)
    (x : Dense.Left d a (Head p k) (Leaf p k) (Band p k) Y)
    (y : Dense.Right d a (Full p k) X (Band p k) Y) (F : X → Pos d a → Label k)
    (h : Pos d a → Head p k) (o : Pos d a → Rest p k) (s : Pos d a → Label k) (w : Y) :
    Dense.get P M (N k) V x y F h o s w = Offers.batch (active L) x y F h o s w := by
  apply Dense.get_eq (T := kernel L) M (N k) V hP
  exact Offers.ordered (active L) (aux (kernel L)) (power_active L) x y F h o s w

theorem request_table (M : Banks.Map (digitKernel p k)) (V : Banks.Map U) (hP : Works L P)
    (z : Pos d a → Mark (Groups k) k) (hz : ∀ i, provider p b (z i))
    (r : Pos d a → Request p k)
    (x : (Pos d a → Full p k) → (Pos d a → Band p k) → Y → ℤ)
    (y : X → (Pos d a → Full p k) → (Pos d a → Band p k) → Y → ℤ)
    (F : X → Pos d a → Label k) (i : X) (w : Y) :
    let h := heads p b z
    let o := slots L z
    let s := labels b z
    let xs := leftBank x r
    let ys := fun u j => rightBank (y j) r u
    Dense.get P M (N k) V xs ys F h o (s+F i) w -
       Offers.extras (active L) xs ys F h o s w i =
    Offers.slot (x (source (blockData p b z+r))) (y i (-second (blockData p b z+r)))
      (low (blockData p b z+r)) w := by
  intro h o s xs ys
  rw [merged_table M V hP]
  exact Post.correct L z hz r x y w F i

end Word3.Wiring
