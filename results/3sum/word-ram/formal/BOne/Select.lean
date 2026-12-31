import BOne.TailActual
import Word3.RankConstruction

/-! First acceptable menu rows with all three actual cardinality
bounds. Both costs refer to the same shifts on the same inputs. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
open scoped Classical
namespace BOne.Screen
open Finset Word3.Rank BOne.Layout
variable {T I G H E U C : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [Fintype T] [Fintype E]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  {L : Layout T I G} {s p n d l a : ℕ} [Fact p.Prime]
  (B : Block L H E U) {A : Finset (Fin s → G)}
  (ha : ∀ x ∈ A, -x ∈ A) (D : Input H E U C s)
  (e : SiteS H E s ≃+ Dig p d) (ell : (Fin s → U) ≃+ Dig p n)
  (h : Color H E U s ≃+ Dig p a) (u : C ≃+ Dig p l)

def frontOnly : Paint H E U C s :=
  let sel := rows B ha D e ell (menu p (d+1) 2) (order p (d+1) 2) (0,0)
  paint e ell (menu p (d+1) 2) sel 0

def selected : Paint H E U C s :=
  chooseTail B A D (frontOnly B ha D e ell) h u (menu p a 1) (order p a 1) (0,0)

theorem full :
    let P := selected B ha D e ell h u
    let v := ∑ x ∈ A, (Windows.tensor B.windows x).views
    let w := A.card * (Fintype.card (Word T I))^s * (Fintype.card E)^s
    (chosen B A D P).card * p^n ≤ 8^n * v ∧
    (providers B A D P).card * p^(2*n) ≤
      8^n * (w+n*(v*(Fintype.card E)^s*p^(2*n))) ∧
    (hits B A D P).card * p^l ≤ 8^l * (providers B A D P).card := by
  have hY := bounds B ha D e ell (menu p (d+1) 2) 0
    (menu_balanced p (d+1) 2) le_rfl (order p (d+1) 2) (0,0) (order_complete _ _ _)
  have hX := tail_bound B D h u (menu p a 1) (A:=A) (menu_balanced p a 1) le_rfl
    (frontOnly B ha D e ell) (order p a 1) (0,0) (order_complete _ _ _)
  exact ⟨hY.1,hY.2,hX⟩

/-- After the last trial the number of nonzero-difference matches is
bounded by two terms. The second one has NO extra front power. -/
theorem combined :
    let P := selected B ha D e ell h u
    let v := ∑ x ∈ A, (Windows.tensor B.windows x).views
    let w := A.card * (Fintype.card (Word T I))^s * (Fintype.card E)^s
    (hits B A D P).card * p^(l+2*n) ≤
      8^(l+n) * (w+n*(v*(Fintype.card E)^s*p^(2*n))) := by
  obtain ⟨_,hx,he⟩ := full B ha D e ell h u
  dsimp only
  rw [pow_add,pow_add,←mul_assoc, mul_assoc (8^l)]
  exact (Nat.mul_le_mul_right _ he).trans
    (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hx)

end BOne.Screen
