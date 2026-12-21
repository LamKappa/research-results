import Word3.RankSide
import Word3.RankStatic

/-!
The first test in all three scan phases has a concrete RAM implementation.
The two sides reuse the same scratch array. Slot 0 accumulates the exact
number of ordered, distinct, same-side collision pairs. The stage accesses
the projected values of representatives by their original positions.
-/

namespace Word3.Rank.Partition
open Word3.Ram DotRam ScanRam
variable {A : Type} [DecidableEq A] {p d h l h' l' K s w r j : ℕ} [hp : Fact p.Prime]
variable {D : Data A p d} {P : Plan p d h l} {S : Shared} {L R : Side A}
variable {I m u : Store}

def collisionCode (p : ℕ) : Code :=
  .seq (.atom (.const 0 0)) (.seq (sideCode p 25) (sideCode p 28))

def collisionTicks (p a b : ℕ) := 16+(sideTicks p a+sideTicks p b+1)+1

def evaluator (p : ℕ) (L R : Side A) : Evaluation :=
  ⟨collisionCode p,fun _ => collisionTicks p L.loc.len R.loc.len⟩

theorem collision_ticks (p a b : ℕ) :
    collisionTicks p a b = (54*p+451)*(a+b)+618 := by
  unfold collisionTicks sideTicks price
  ring

structure Prepared (D : Data A p d) (P : Plan p d h l) (S : Shared)
    (L R : Side A) (K s w : ℕ) : Prop where
  left : L.items.toFinset = D.left
  right : R.items.toFinset = D.right
  leftCodes : Codes L.items.toFinset (P.full ∘ D.x) L.key L.items.length
  rightCodes : Codes R.items.toFinset (P.full ∘ D.y) R.key R.items.length
  leftShape : Shape S L.loc p 25 s
  rightShape : Shape S R.loc p 28 s
  leftPos : ∀ i ∈ L.items, L.pos i < S.stride
  rightPos : ∀ i ∈ R.items, R.pos i < S.stride
  endRows : S.base+FieldRam.height p d K*S.stride ≤ S.tmp
  capacity : s ≤ w
  prime : p ≤ w
  scores : L.loc.len^2 + R.loc.len^2 ≤ w

def supplied (D : Data A p d) (S : Shared) (L R : Side A) (K : ℕ) (m : Store) : Prop :=
  Resident m S 25 L ∧ Resident m S 28 R ∧
  ∀ j < FieldRam.height p d K,
    let row := menu p d K (FieldRam.atRow p d K j)
    (∀ i ∈ L.items, m (rowBase S j+L.pos i) = ↑(row (D.x i)).val) ∧
    (∀ i ∈ R.items, m (rowBase S j+R.pos i) = ↑(row (D.y i)).val)

theorem Prepared.bound (h : Prepared D P S L R K s w) (hj : j < FieldRam.height p d K) :
    rowBase S j + S.stride ≤ S.tmp := by
  have he := Nat.mul_le_mul_right S.stride hj
  rw [Nat.succ_mul] at he
  exact (show S.base+j*S.stride+S.stride ≤ S.base+FieldRam.height p d K*S.stride by omega).trans h.endRows

theorem Prepared.stable (hpre : Prepared D P S L R K s w)
    (h : supplied D S L R K m) {z : ℕ} (he : Ranges m u S z) :
    supplied D S L R K u := by
  obtain ⟨hl,hr,vals⟩ := h
  refine ⟨hl.move hpre.leftShape he,hr.move hpre.rightShape he,?_⟩
  intro t ht
  obtain ⟨vl,vr⟩ := vals t ht
  have hlo : 22 ≤ rowBase S t := hpre.leftShape.matrix.trans (Nat.le_add_right _ _)
  have hh := hpre.bound ht
  exact ⟨fun i hi => (he _ (by omega) (Or.inl (by have := hpre.leftPos i hi;omega))).trans
      (vl i hi),fun i hi => (he _ (by omega) (Or.inl (by have := hpre.rightPos i hi;omega))).trans
      (vr i hi)⟩

theorem both (I : Store) (r : ℕ) (hpre : Prepared D P S L R K s w)
    (hm : supplied D S L R K m) (hj : j < FieldRam.height p d K) (h6 : m 6 = j)
    {Q : Plan p d h' l'} (href : P.Refines Q (menu p d K (FieldRam.atRow p d K j))) :
    ∃ out, Run I r s w (collisionCode p) m out (collisionTicks p L.loc.len R.loc.len) ∧
      out 0 = ↑(D.collision Q) ∧ preserve m out ∧
      Ranges m out S (max (top S L p) (top S R p)) := by
  let m₀ := set m 0 0
  have hw := hpre.capacity
  have hs := hpre.leftShape.temp
  have hh := hpre.leftShape.words
  have hmax := hpre.scores
  have init : Run I r s w (.atom (.const 0 0)) m m₀ 16 :=
    atom_value (i := .const 0 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have same : Ranges m m₀ S S.tmp := fun i hi _ => set_ne _ _ (by omega)
  have data₀ := hpre.stable hm same
  obtain ⟨u,_,runL,scoreL,_,_,presL,frmL⟩ := side_run (acc := 0) I r hw hpre.prime
    hpre.leftShape data₀.1 ((set_ne _ _ (by decide)).trans h6) (set_same _ _ _) (by omega)
    (hpre.bound hj) hpre.leftPos href hpre.leftCodes ((data₀.2.2 j hj).1)
  rw [Nat.zero_add] at scoreL
  have data₁ := hpre.stable data₀ frmL
  have h6' : u 6 = j :=
    (presL _ (by decide) (by decide)).trans ((set_ne _ _ (by decide)).trans h6)
  have ht : aScore L.items.toFinset (Q.full ∘ D.x) + R.loc.len^2 ≤ w := by
    have hb := aScore_le L.items.toFinset (Q.full ∘ D.x)
    rw [List.toFinset_card_of_nodup L.unique,L.length] at hb
    omega
  obtain ⟨v,_,runR,scoreR,_,_,presR,frmR⟩ := side_run I r hw hpre.prime hpre.rightShape
    data₁.2.1 h6' scoreL ht (hpre.bound hj) hpre.rightPos href hpre.rightCodes
    ((data₁.2.2 j hj).2)
  have pres₀ : preserve m m₀ := fun _ hi _ => set_ne _ _ (by omega)
  refine ⟨v,.seq init (.seq runL runR),?_,(pres₀.trans presL).trans presR,?_⟩
  · rw [hpre.left,hpre.right] at scoreR
    exact scoreR
  intro t ht hi
  exact (frmR t ht (by omega)).trans ((frmL t ht (by omega)).trans (same t ht (by omega)))

theorem first_evaluation (I : Store) (r : ℕ) (hpre : Prepared D P S L R K s w)
    (checks : Checks (Index p d K)) (payload : Payload)
    (Q : Index p d K → Plan p d h' l')
    (href : ∀ i, P.Refines (Q i) (menu p d K i))
    (first : ∀ i, checks.first.value i = D.collision (Q i))
    (input : ∀ m, payload.data m → supplied D S L R K m)
    (stable : ∀ m u, payload.data m → Ranges m u S (max (top S L p) (top S R p)) →
      payload.data u) :
    Evaluates (menuContext p d K checks payload) I r s w (evaluator p L R)
      checks.first (fun _ => True) := by
  intro j hj _ m hm
  obtain ⟨out,run,hscore,pres,frame⟩ :=
    both I r hpre (input _ hm.data) hj hm.curr (href (FieldRam.atRow p d K j))
  refine ⟨out,_,run,le_rfl,?_,stable _ _ hm.data frame,pres⟩
  rw [first]
  exact hscore

end Word3.Rank.Partition
