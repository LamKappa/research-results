import BOne.TailScores

/-! Exact partial scoring conditions for the rows that are actually
tested. The prefix is a projection onto initial coordinates, padding all
later coordinates by zero. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne
open Finset Word3.Rank
variable {p n t : ℕ}

namespace Menu
variable {M U Z : Type} [AddCommGroup U]

def initials (ell : U ≃+ Dig p n) (t : ℕ) : U →+ U :=
  ell.symm.toAddMonoidHom.comp ((clip t).comp ell.toAddMonoidHom)

theorem idempotent (ell : U ≃+ Dig p n) (t : ℕ) (x : U) :
    initials ell t (initials ell t x) = initials ell t x := by
  change ell.symm (clip t (ell (ell.symm (clip t (ell x))))) = _
  rw [AddEquiv.apply_symm_apply]
  apply congrArg ell.symm
  change clip t (clip t (ell x)) = clip t (ell x)
  funext i
  by_cases hi : i.val < t <;> simp [clip,hi]

theorem partial_eq [Fact p.Prime] (ell : U ≃+ Dig p n) (f : M → Z → ZMod p) (r : Fin n → M)
    (z : Z) (x : U) :
    Front.matchesTo f r t z (ell x) ↔
      initials ell t (values ell f r z) = initials ell t x := by
  unfold initials values
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply,
    EmbeddingLike.apply_eq_iff_eq,clipped]
  rfl

end Menu

namespace Screen
variable {T I G H E U C M : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  {L : Layout T I G} {s d : ℕ} [Fact p.Prime]
  (D : Input H E U C s)
  (e : SiteS H E s ≃+ Dig p d) (ell : (Fin s → U) ≃+ Dig p n)
  (f : M → Row p (d+1)) (r : Fin n → M)
  (last : Color H E U s →+ C)

theorem receiver_at (t : ℕ) (a : AxisS H E U s) :
    let π := Menu.initials ell t
    Front.matchesTo (Menu.tests e f) r t a.1 (contrast D ell a) ↔
      π a.2 = π (D.c (paint e ell f r last) a.1) := by
  intro π
  rw [contrast, Menu.partial_eq,Cells.c,add_assoc]
  change π _ = _ ↔ _ = π (_ + (Menu.linear e ell f r a.1 + Menu.values ell (Menu.tests e f) r 0))
  rw [Menu.eval_affine,map_sub,map_add,eq_sub_iff_add_eq',eq_comm]

theorem provider_at (t : ℕ) (q : Color H E U s) (j : Fin s → E) :
    let y := (q.2,j)
    let x := q.1.1 - y
    let v := (D.F x).1 + (D.G y).1
    let P := paint e ell f r last
    let π := Menu.initials ell t
    Front.matchesTo (Menu.tests e f) r t q.1.1 (ell (q.1.2-v)) ↔
      π (D.a P x + D.b P y) = π q.1.2 := by
  intro y x v P π
  have h : D.a P x + D.b P y = v + Menu.values ell (Menu.tests e f) r q.1.1 := by
    unfold Cells.a Cells.b x P v
    rw [← Menu.eval_affine e ell f r q.1.1,map_sub]
    change (D.F _).1 + (Menu.linear e ell f r q.1.1 - Menu.linear e ell f r y) +
      ((D.G y).1 + Menu.linear e ell f r y + Menu.values ell (Menu.tests e f) r 0) = _
    abel
  rw [Menu.partial_eq,h,map_add,map_sub,eq_sub_iff_add_eq']

variable (B : Block L H E U) {A : Finset (Fin s → G)} (ha : ∀ x ∈ A, -x ∈ A)
  [Fintype E] [Fintype T]

def rightTest (D : Input H E U C s) (P : Paint H E U C s)
    (π : (Fin s → U) →+ (Fin s → U)) (q : Color H E U s) (j : Fin s → E) :=
  let y := (q.2,j)
  π (D.a P (q.1.1-y) + D.b P y) = π q.1.2

def leftTest (B : Block L H E U) (D : Input H E U C s) (P : Paint H E U C s)
    (π : (Fin s → U) →+ (Fin s → U)) (w : Words T I s) :=
  good B w ∧ π (decode B w).1.2 = π (D.c P (decode B w).1.1)

theorem active_at (t : ℕ) (w : Event L E A) :
    let P := paint e ell f r last
    let π := Menu.initials ell t
    w ∈ (tests B ha D ell).supply (Menu.tests e f) r t ↔
      leftTest B D P π w.2.1 ∧ rightTest D P π (supplier B w) w.2.2 := by
  rw [Front.supply_iff,Front.kept_iff]
  simp only [tests,forward,usable,visibleRow,valid,read,receiver_at D e ell f r last]
  exact and_congr_right' (provider_at D e ell f r last t (supplier B w) w.2.2)

end Screen
end BOne
