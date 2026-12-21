import Word3.StreamPack
import Word3.IntegerTable
import Word3.Rule

/-!
Compact label encodings are explicit equivalences for the fixed alphabets.
They can be chosen to match a caller's existing order. No runtime search for
an embedding, inverse, or sparse index is assumed.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {A B C : Type} {a b c R d F X Y N t f u v : ℕ}

def coordinates (ea : A ≃ Fin a) (d : ℕ) : (Fin d → A) ≃ Index a d where
  toFun x i := ea (x i)
  invFun x i := ea.symm (x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def packVec (ea : A ≃ Fin a) (x : (Fin d → A) → ℤ) : Vec a d :=
  fun i => x ((coordinates ea d).symm i)

def packedEmbedding (ea : A ≃ Fin a) (e : A ↪ Fin R) : Fin a ↪ Fin R :=
  ea.symm.toEmbedding.trans e

theorem packVec_at (ea : A ≃ Fin a) (x : (Fin d → A) → ℤ) (i : Fin d → A) :
    packVec ea x (coordinates ea d i) = x i := by simp [packVec]

theorem spread_at (ea : A ≃ Fin a) (e : A ↪ Fin R) (i : Fin d → A) :
    spread (packedEmbedding ea e) d (coordinates ea d i) = IntegerTable.spread e d i := by
  funext k
  change e (ea.symm (ea (i k))) = e (i k)
  rw [Equiv.symm_apply_apply]

theorem widen_eq [Fintype A] (ea : A ≃ Fin a) (e : A ↪ Fin R) (x : (Fin d → A) → ℤ) :
    widen (packedEmbedding ea e) (packVec ea x) = Denom.pad (IntegerTable.spread e d) x := by
  funext y
  unfold widen Denom.pad
  symm
  apply Fintype.sum_equiv (coordinates ea d)
  intro i
  rw [spread_at, packVec_at]

def bank (ea : A ≃ Fin a) (x : Fin F → (Fin d → A) → ℤ) : Fin F → Vec a d :=
  fun i => packVec ea (x i)

def At (ea : A ≃ Fin a) (x : Fin F → (Fin d → A) → ℤ) (m : Store) (p : ℕ) :=
  ∀ i : Fin F, ∀ j, m (p+i.val*a^d+offset (coordinates ea d j)) = x i j

theorem at_iff (ea : A ≃ Fin a) (x : Fin F → (Fin d → A) → ℤ) (m : Store) (p : ℕ) :
    At ea x m p ↔ Slab m p (bank ea x) := by
  constructor
  · intro h i j
    obtain ⟨v,rfl⟩ := (coordinates ea d).surjective j
    exact (h i v).trans (packVec_at ea (x i) v).symm
  · intro h i j
    exact (h i (coordinates ea d j)).trans (packVec_at _ _ _)

theorem bank_bound {ea : A ≃ Fin a} {x : Fin F → (Fin d → A) → ℤ}
    (hx : ∀ i j, (x i j).natAbs ≤ X) : SlabCap (bank ea x) X :=
  fun i j => hx i ((coordinates ea d).symm j)

def squareSpec (P : IntegerTable.Square A C B R) (ea : A ≃ Fin a)
    (eb : B ≃ Fin b) (ec : C ≃ Fin c) : Spec a b c R where
  left := packedEmbedding ea P.ia
  right := packedEmbedding eb P.ib
  result := packedEmbedding ec P.ic
  mode := .three P.left P.right P.out

variable [Fintype A] [Fintype B]

def squareValue (P : IntegerTable.Square A C B R)
    (x : (Fin d → A) → ℤ) (y : (Fin d → B) → ℤ) (z : Fin d → C) : ℤ :=
  Kron.contract P.left P.right P.out (Denom.pad (IntegerTable.spread P.ia d) x)
    (Denom.pad (IntegerTable.spread P.ib d) y) (IntegerTable.spread P.ic d z)

theorem square_value (P : IntegerTable.Square A C B R) (ea : A ≃ Fin a)
    (eb : B ≃ Fin b) (ec : C ≃ Fin c) (x : (Fin d → A) → ℤ)
    (y : (Fin d → B) → ℤ) (z : Fin d → C) :
    (squareSpec P ea eb ec).value (packVec ea x) (packVec eb y) (coordinates ec d z) =
      squareValue P x y z := by
  simp only [Spec.value, squareSpec, select, Mode.apply, spread_at, widen_eq, squareValue]

theorem square_run {D : Device} {m : Store} {g p q z : ℕ}
    (P : IntegerTable.Square A C B R) (ea : A ≃ Fin a) (eb : B ≃ Fin b) (ec : C ≃ Fin c)
    (x : Fin F → (Fin d → A) → ℤ) (y : Fin F → (Fin d → B) → ℤ)
    (hN : 2 ≤ N) (hR : 1 < R) (hr : R^d ≤ N^t) (hF : F ≤ N^f)
    (hx : ∀ i j, (x i j).natAbs ≤ N^u) (hy : ∀ i j, (y i j).natAbs ≤ N^v)
    (hl : Layout D.words g p q z a b c R d F) (hs : D.words ≤ D.limit)
    (hw : N^(squareSpec P ea eb ec).width t f u v ≤ D.limit)
    (hc : Header R d F g p q z m) (ha : At ea x m p) (hb : At eb y m q) :
    let T := squareSpec P ea eb ec
    T.program.size ≤ D.limit ∧
    ∃ n, Run D.input D.length D.words D.limit T.program m n (T.ticks d F) ∧
      T.ticks d F ≤ 196+90*d+F*(windowFactor R*((d+1)*R^d)) ∧
      At ec (fun i => squareValue P (x i) (y i)) n z ∧ Header R d F g p q z n ∧
      Keeps g (R^d) z (F*c^d) m n := by
  let T := squareSpec P ea eb ec
  obtain ⟨hcode,_,hf,hfit⟩ := T.width_ok hN hR hr hF (le_refl (N^u)) (le_refl (N^v)) hw
  obtain ⟨n,hrun,hhead,ho,hframe⟩ := program_run (I := D.input) (l := D.length)
    hl hR hs hf hfit hc ((at_iff _ _ _ _).mp ha) ((at_iff _ _ _ _).mp hb)
    (bank_bound hx) (bank_bound hy)
  exact ⟨hcode,n,hrun,T.ticks_bound hR _ _,fun i j =>
    (ho i (coordinates ec d j)).trans (square_value _ _ _ _ _ _ _),hhead,hframe⟩

theorem square_scaled {T : A → C → B → ℚ} {P : IntegerTable.Square A C B R}
    (hP : P.Valid T) (x : (Fin d → A) → ℤ) (y : (Fin d → B) → ℤ) (z : Fin d → C) :
    (squareValue P x y z : ℚ) = P.scale^d * IntegerTable.sum T x y z :=
  IntegerTable.exact_scaled P hP x y z

end Word3.Stream
