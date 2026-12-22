import RP.SF167.WrittenLP
namespace R67.Matrix
noncomputable section
open Finset
open scoped Classical
variable {V E D X Y : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D]

open Form
variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
    (g : Net V E D) {P : Finset E} {z : Values E D} {es : List E} {n : ℕ}
    {a : Front E D} {M : Market E D} {f : D → E → ℚ} {x : E → ℚ}

variable (a : Front E D) (es : List E)


def baseCount (m v d : ℕ) := m*2+d*(m*2+v*2)

def countAt (m v d : ℕ) : ℕ → ℕ
  | 0 => baseCount m v d
  | n+1 => baseCount m v d + (m*v*2+3 + slots*(m+1+countAt m v d n))

def sizeAt (m v d : ℕ) := m*2 + countAt m v d depth

theorem size_univ {I : Type} [Fintype I] [QCode I] (f : I → Rows X) {m : ℕ}
    (h : ∀ i, (f i).length ≤ m) :
    (each univ f).length ≤ Fintype.card I*m :=
  (extent _ f (fun _ _ => h _)).trans_eq (by rw [card_univ])

omit [DecidableEq E] in
omit [DecidableEq D] in
theorem size_supports (P : Finset E) :
    (supports g P).length ≤ baseCount (Fintype.card E) (Fintype.card V) (Fintype.card D) := by
  rw [supports,baseCount,List.length_append]
  refine Nat.add_le_add (size_univ _ (fun _ => le_rfl)) ?_
  apply size_univ
  intro d
  rw [List.length_append]
  exact Nat.add_le_add (size_univ _ (fun _ => le_rfl)) (size_univ _ (fun _ => le_rfl))

omit [DecidableEq D] [QCode V] [QCode E] in
theorem size_limits (P : Finset E) :
    (limits g es P).length ≤ Fintype.card E*Fintype.card V*2 := by
  unfold limits
  exact (extent _ _ (m:=2) (fun _ _ => le_rfl)).trans
    (Nat.mul_le_mul_right _ (observed_bound g es P))

omit [DecidableEq D] [QCode V] in
theorem size_gate (P : Finset E) (i : Slot) :
    (gate g a es P i).length ≤ Fintype.card E + 1 := by
  dsimp only [gate]
  rw [List.length_append]
  exact Nat.add_le_add ((size_univ _ (m:=1) (fun _ => le_rfl)).trans_eq (Nat.mul_one _)) le_rfl

omit [DecidableEq D] in
theorem size_tree (n : ℕ) (P : Finset E) :
    (subtree g a es n P).length ≤
      countAt (Fintype.card E) (Fintype.card V) (Fintype.card D) n := by
  induction n generalizing P with
  | zero => exact size_supports g P
  | succ n ih =>
    rw [subtree,countAt,List.length_append,List.length_append,List.length_append]
    refine Nat.add_le_add (size_supports g P)
      (Nat.add_le_add (Nat.add_le_add (size_limits g es P) le_rfl) ?_)
    conv_rhs => lhs; rw [← Fintype.card_fin slots]
    apply size_univ
    intro i
    rw [List.length_append,renamed,List.length_map]
    exact Nat.add_le_add (size_gate _ _ _ _ _) (ih _)

theorem size_system :
    (system g).rows.length ≤ sizeAt (Fintype.card E) (Fintype.card V) (Fintype.card D) := by
  dsimp only [system,build]
  rw [sizeAt,List.length_append]
  exact Nat.add_le_add (size_univ _ (fun _ => le_rfl)) (size_tree _ _ _ _ _)
end
end R67.Matrix
