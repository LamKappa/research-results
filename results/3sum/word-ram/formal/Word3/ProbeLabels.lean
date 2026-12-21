import Word3.ProbeThin
import Word3.ProbeHistory
import Word3.ProbeCell
import Word3.Rank

/-! Regrouping the selected projection coordinates leaves both the
cell number and the complete additive incidence test unchanged. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

section
variable {p m h l d v : ℕ} [Fact p.Prime] {F D : Type} [AddCommGroup F] [AddCommGroup D]
    (π : Prefix p m d F D) (y : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p v)

theorem label_test (a b c : Rank.Dig p m) :
    labelOf π y a + labelOf π y b = labelOf π y c ↔
      π (a+b) = π c ∧ y (a+b) = y c := by
  rw [map_add,map_add]
  simp only [labelOf,Prod.mk_add_mk,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hs,hf⟩,hd,hy⟩
    exact ⟨Prod.ext hs (Prod.ext hf hd),hy⟩
  · rintro ⟨h,hy⟩
    exact ⟨⟨congrArg Prod.fst h,congrArg (fun x => x.2.1) h⟩,congrArg (fun x => x.2.2) h,hy⟩

end

variable {α G T H A J I : Type} {m k d v h l : ℕ}
  [Fintype G] [DecidableEq G]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [DecidableEq α]
  (b : Block G T H (A × J) A k) (R : Rows I (ell p d) k)
  (X : Rank.Data α p m) (E : Split p h l d (Hi I H A) (Band I T J)) (K v : ℕ)

theorem projected_iff (a u c : α) (e : Rank.Dig p h) :
    let L := projected X (middle E X K) (tailMap b R X E K v)
    let P := (history b R X E K v).1
    (L.x a).1 = E.high e ∧ L.x a + L.y u = L.z c ↔
      P.high (X.x a) = e ∧ P.full (X.x a) + P.full (X.y u) = P.full (X.z c) := by
  intro L P
  have hi : (L.x a).1 = E.high e ↔ P.high (X.x a) = e := by
    unfold P
    rw [same_high]
    exact E.high.injective.eq_iff
  have he : L.x a + L.y u = L.z c ↔ P.full (X.x a) + P.full (X.y u) = P.full (X.z c) := by
    rw [←map_add]
    exact (label_test (middle E X K) (tailMap b R X E K v) (X.x a) (X.y u) (X.z c)).trans
      (same_pass b R X E K v _ _).symm
  exact and_congr hi he

variable (x : Instance) (D : Rank.Data ℤ p m)

def trimmed :=
  let P := (history b R D E K v).1
  let t := Rank.tags D P
  (projected D (middle E D K) (tailMap b R D E K v)).trim
    (Labels.singles (Grouped.keys x.A) t.left) (Labels.singles (Grouped.keys x.B) t.right)
    (Grouped.keys x.C)

theorem trimmed_eq (c : ℤ) (e : Rank.Dig p h) :
    let L := trimmed b R E K v x D
    let T := Rank.tags D (history b R D E K v).1
    Labels.live x T c e = (L.left ×ˢ L.right).filter
      (fun r => (L.x r.1).1 = E.high e ∧ L.x r.1 + L.y r.2 = L.z c) := by
  intro L T
  ext r
  rw [Labels.live_iff,mem_filter,mem_product]
  have he := projected_iff b R D E K v r.1 r.2 c e
  dsimp only at he
  rw [and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => he.symm

theorem trimmed_bilinear (c : ℤ) (e : Rank.Dig p h) (f g : ℤ → ℤ) :
    Cell (trimmed b R E K v x D) f g c (E.high e).1 (E.high e).2 =
      Word3.Zero.bilinear (Labels.live x (Rank.tags D (history b R D E K v).1) c e) f g := by
  rw [Word3.Zero.bilinear,trimmed_eq]
  rw [sum_filter,sum_product]
  rfl

end Word3.Probe
