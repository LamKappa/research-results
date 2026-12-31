import Word3.Rank
import Word3.OriginalRows

/-! The manuscript takes right columns in the third projection test.
The W1 selector takes left columns. These scores on identical inputs
need not coincide. Reindexing ordered pairs while *also exchanging the
input roles* recovers the manuscript test, including all tuple weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace BOne.Roles
open Word3 Word3.Rank Finset
variable {p d h l k : ℕ} [Fact p.Prime]

def exchange (D : Data ℤ p d) : Data ℤ p d :=
  ⟨D.right,D.left,D.target,D.y,D.x,D.z⟩

def rightKey (D : Data ℤ p d) (r : ℤ × ℤ) := D.y r.2
def third (D : Data ℤ p d) (P : Plan p d h l) (k : ℕ) :=
  ∑ c ∈ D.target,
    cTarget (D.records P c) (rightKey D) (Word3.Rank.residual D.x D.y (D.z c))
      (P.high ∘ rightKey D) k

variable (D : Data ℤ p d) (P : Plan p d h l)

omit [Fact p.Prime] in
theorem twice : exchange (exchange D) = D := rfl

theorem records (c : ℤ) (r : ℤ × ℤ) :
    r.swap ∈ (exchange D).records P c ↔ r ∈ D.records P c := by
  simp only [Data.records,mem_kept,exchange,Prod.fst_swap,Prod.snd_swap,Word3.Rank.residual]
  rw [add_comm (D.y r.2)]
  exact and_congr and_comm Iff.rfl

theorem columns_eq (c : ℤ) (u : Fin k → ℤ × ℤ) :
    columns (first (exchange D).x)
      (Word3.Rank.residual (exchange D).x (exchange D).y ((exchange D).z c))
      (Prod.swap ∘ u) =
    columns (rightKey D) (Word3.Rank.residual D.x D.y (D.z c)) u := by
  funext j
  cases j with
  | inl => rfl
  | inr i =>
    change D.y (u i).2 + D.x (u i).1 - D.z c = D.x (u i).1 + D.y (u i).2 - D.z c
    rw [add_comm]

theorem right_eq (k : ℕ) : third D P k = (exchange D).cert P k := by
  rw [third,Data.cert]
  refine sum_congr rfl fun c _ => ?_
  unfold cTarget
  refine sum_bij' (fun u _ => Prod.swap ∘ u) (fun u _ => Prod.swap ∘ u) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro u hu
    obtain ⟨hs,ht⟩ := mem_within.mp hu
    exact mem_within.mpr ⟨fun i => (records D P c _).mpr (hs i),ht⟩
  · intro u hu
    obtain ⟨hs,ht⟩ := mem_within.mp hu
    exact mem_within.mpr ⟨fun i => (records D P c (u i).swap).mp (hs i),ht⟩
  · intro u _
    rw [columns_eq]

theorem paired (k : ℕ) :
    (exchange D).collision P = D.collision P ∧
    (exchange D).bucket P k = D.bucket P k ∧
    (exchange D).cert P k = third D P k ∧ D.cert P k = third (exchange D) P k := by
  refine ⟨?_,?_,(right_eq D P k).symm,?_⟩
  · simp only [Data.collision,exchange,add_comm]
  · simp only [Data.bucket,exchange]
    rw [add_comm (bScore D.right _ _ _)]
  · rw [right_eq,twice]

def turn (x : Instance) : Instance := ⟨x.b,x.a,x.c,x.B,x.A,x.C,x.g,x.f⟩

theorem turn_twice (x : Instance) : turn (turn x) = x := rfl

theorem admissible {n κ w : ℕ} {x : Instance} (h : Admissible x n κ w) :
    Admissible (turn x) n κ w :=
  ⟨h.lengthB,h.lengthA,h.lengthC,h.valuesB,h.valuesA,h.valuesC,h.weightsB,h.weightsA⟩

omit [Fact p.Prime] in
theorem signed (x : Instance) (radix off : ℕ) (c : Carry.Pattern d) :
    exchange (signedData p x radix off c) = signedData p (turn x) radix off c := rfl

theorem signed_scores (x : Instance) (radix off : ℕ) (c : Carry.Pattern d)
    (P : Plan p (d+1) h l) (k : ℕ) :
    let L := signedData p x radix off c
    let R := signedData p (turn x) radix off c
    R.collision P = L.collision P ∧ R.bucket P k = L.bucket P k ∧
      R.cert P k = third L P k ∧ L.cert P k = third R P k :=
  by
    dsimp only
    rw [← signed]
    exact paired (signedData p x radix off c) P k

end BOne.Roles
