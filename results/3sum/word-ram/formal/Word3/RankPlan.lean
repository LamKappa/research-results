import Word3.RankStep

/-! Joint finite scores on three input sets. Both source labels and the
target label are obtained from one and the same pair of linear maps. -/

namespace Word3.Rank
open Finset

structure Data (A : Type) (p d : ℕ) where
  left : Finset A
  right : Finset A
  target : Finset A
  x : A → Dig p d
  y : A → Dig p d
  z : A → Dig p d

structure Plan (p d h l : ℕ) where
  high : Dig p d →ₗ[ZMod p] Dig p h
  low : Dig p d →ₗ[ZMod p] Dig p l

variable {A : Type} {p d h l h' l' k n : ℕ} [hp : Fact p.Prime]

namespace Data
structure Valid (D : Data A p d) : Prop where
  left : Set.InjOn D.x ↑D.left
  right : Set.InjOn D.y ↑D.right
  target : Set.InjOn D.z ↑D.target

structure Sizes (D : Data A p d) (n : ℕ) : Prop where
  left : D.left.card ≤ n
  right : D.right.card ≤ n
  target : D.target.card ≤ n
end Data

namespace Plan

def full (P : Plan p d h l) : Dig p d →ₗ[ZMod p] Dig p h × Dig p l := P.high.prod P.low

def empty (p d : ℕ) : Plan p d 0 0 := ⟨0,0⟩

def prepend (L : Dig p d →ₗ[ZMod p] Dig p h) (r : Row p d) :
    Dig p d →ₗ[ZMod p] Dig p (h+1) where
  toFun x := Fin.cons (r x) (L x)
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp
  map_smul' c x := by
    funext i
    cases i using Fin.cases <;> simp

theorem prepend_eq (L : Dig p d →ₗ[ZMod p] Dig p h) (r : Row p d) (u v : Dig p d) :
    prepend L r u = prepend L r v ↔ L u = L v ∧ r u = r v := by
  constructor
  · intro e
    exact ⟨funext fun i => congrFun e i.succ, congrFun e 0⟩
  · rintro ⟨he,hr⟩
    change (Fin.cons (r u) (L u) : Dig p (h+1)) = Fin.cons (r v) (L v)
    rw [he,hr]

def highStep (P : Plan p d h l) (r : Row p d) : Plan p d (h+1) l :=
  ⟨prepend P.high r, P.low⟩

def lowStep (P : Plan p d h l) (r : Row p d) : Plan p d h (l+1) :=
  ⟨P.high,prepend P.low r⟩

def Refines (P : Plan p d h l) (P' : Plan p d h' l') (r : Row p d) : Prop :=
  ∀ u v, P'.full u = P'.full v ↔ P.full u = P.full v ∧ r u = r v

theorem highStep_refines (P : Plan p d h l) (r : Row p d) :
    P.Refines (P.highStep r) r := by
  intro u v
  simp [full,highStep,prepend_eq,and_assoc,and_comm]

theorem lowStep_refines (P : Plan p d h l) (r : Row p d) :
    P.Refines (P.lowStep r) r := by
  intro u v
  simp [full,lowStep,prepend_eq,and_assoc]

theorem Refines.zero {P : Plan p d h l} {P' : Plan p d h' l'} {r : Row p d}
    (he : P.Refines P' r) (w : Dig p d) :
    P'.full w = 0 ↔ P.full w = 0 ∧ r w = 0 := by
  simpa using he w 0

end Plan

namespace Data
variable [DecidableEq A] (D : Data A p d) (P : Plan p d h l)

def collision : ℕ :=
  aScore D.left (P.full ∘ D.x) + aScore D.right (P.full ∘ D.y)

def bucket (k : ℕ) : ℕ :=
  bScore D.left D.x (P.full ∘ D.x) k + bScore D.right D.y (P.full ∘ D.y) k +
  bScore D.target D.z (P.full ∘ D.z) k

def records (c : A) := kept D.left D.right D.x D.y (D.z c) P.full

def cert (k : ℕ) : ℕ :=
  ∑ c ∈ D.target, cTarget (D.records P c) (first D.x) (residual D.x D.y (D.z c))
    (P.high ∘ first D.x) k

theorem collision_bound (hn : D.Sizes n) :
    D.collision P ≤ 2*n^2 := by
  rw [two_mul]
  apply Nat.add_le_add
  · exact (aScore_le _ _).trans (Nat.pow_le_pow_left hn.left _)
  · exact (aScore_le _ _).trans (Nat.pow_le_pow_left hn.right _)

omit [DecidableEq A] in
theorem bucket_bound (hn : D.Sizes n) (k : ℕ) :
    D.bucket P k ≤ 3*n^k*d.choose k := by
  have ha := (bScore_le D.left D.x (P.full ∘ D.x) k).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn.left _))
  have hb := (bScore_le D.right D.y (P.full ∘ D.y) k).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn.right _))
  have hc := (bScore_le D.target D.z (P.full ∘ D.z) k).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn.target _))
  exact le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) (le_of_eq (by ring))

omit [DecidableEq A] in
theorem cert_bound (hn : D.Sizes n) (k : ℕ) :
    D.cert P k ≤ n^(2*k+1)*d.choose (2*k) := by
  unfold cert
  have bound (c : A) : (D.records P c).card ≤ n^2 := by
    unfold records kept
    exact (card_filter_le _ _).trans (by rw [card_product, sq]; exact Nat.mul_le_mul hn.left hn.right)
  calc
    _ ≤ ∑ _c ∈ D.target, (n^2)^k*d.choose (2*k) :=
      sum_le_sum fun c _ => (cTarget_le _ _ _ _ _).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bound c) _))
    _ = D.target.card * ((n^2)^k*d.choose (2*k)) := sum_const_nat fun _ _ => rfl
    _ ≤ n * ((n^2)^k*d.choose (2*k)) := Nat.mul_le_mul_right _ hn.target
    _ = _ := by rw [pow_succ n (2*k),pow_mul n 2 k]; ring

end Data
end Word3.Rank
