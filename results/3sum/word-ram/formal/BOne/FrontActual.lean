import BOne.PhysicalTests
import BOne.Affine

/-! Specialization to the colour maps of the input tables. The right
shift contains the constant term while the left shift does not. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
open scoped Classical
namespace BOne.Screen
open Finset Word3.Rank BOne.Layout
variable {T I G H E U C M : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  {L : Layout T I G} {s p n d : ℕ} [Fact p.Prime]

variable (B : Block L H E U) {A : Finset (Fin s → G)}
  (ha : ∀ x ∈ A, -x ∈ A) (D : Input H E U C s)
  (e : SiteS H E s ≃+ Dig p d) (ell : (Fin s → U) ≃+ Dig p n)
  (f : M → Row p (d+1)) (r : Fin n → M)

abbrev Color (H E U : Type) (s : ℕ) := Pt (Fin s → H) (Fin s → E) (Fin s → U)
abbrev Paint (H E U C : Type) [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
    [AddCommGroup C] (s : ℕ) := Shifts (Fin s → H) (Fin s → E) (Fin s → U) C

def paint (e : SiteS H E s ≃+ Dig p d) (ell : (Fin s → U) ≃+ Dig p n)
    (f : M → Row p (d+1)) (r : Fin n → M) (last : Color H E U s →+ C) : Paint H E U C s where
  linear := Menu.linear e ell f r
  offset := Menu.values ell (Menu.tests e f) r 0
  last := last

variable (endMap : Color H E U s →+ C)

theorem receiver (a : AxisS H E U s) :
    Front.matchesTo (Menu.tests e f) r n a.1 (contrast D ell a) ↔
      a.2 = D.c (paint e ell f r endMap) a.1 := by
  rw [contrast,Menu.all,Cells.c,add_assoc]
  change _ ↔ _ = _ + (Menu.linear e ell f r a.1 + Menu.values ell (Menu.tests e f) r 0)
  rw [Menu.eval_affine,eq_sub_iff_add_eq',eq_comm]

theorem provider (q : Color H E U s) (j : Fin s → E) :
    let y := (q.2,j)
    let x := q.1.1 - y
    let v := (D.F x).1 + (D.G y).1
    let t := paint e ell f r endMap
    Front.matchesTo (Menu.tests e f) r n q.1.1 (ell (q.1.2-v)) ↔
      D.a t x + D.b t y = q.1.2 := by
  intro y x v t
  have h : D.a t x + D.b t y = v + Menu.values ell (Menu.tests e f) r q.1.1 := by
    unfold Cells.a Cells.b x t v
    rw [← Menu.eval_affine e ell f r q.1.1,map_sub]
    change (D.F _).1 + (Menu.linear e ell f r q.1.1 - Menu.linear e ell f r y) +
      ((D.G y).1 + Menu.linear e ell f r y + Menu.values ell (Menu.tests e f) r 0) = _
    abel
  rw [Menu.all,eq_sub_iff_add_eq',h]

variable [Fintype T] [Fintype E]

def chosen (B : Block L H E U) (A : Finset (Fin s → G)) (D : Input H E U C s)
    (P : Paint H E U C s) : Finset (Visible L A) :=
  univ.filter fun a => usable B a ∧ (visibleRow B a).2 = D.c P (visibleRow B a).1

def providers (B : Block L H E U) (A : Finset (Fin s → G)) (D : Input H E U C s)
    (P : Paint H E U C s) : Finset (Event L E A) :=
  univ.filter fun w =>
    let q := supplier B w
    let y := (q.2,w.2.2)
    forward L w ∈ chosen B A D P ∧ D.a P (q.1.1-y) + D.b P y = q.1.2

omit [Fintype E] in
theorem chosen_eq :
    (tests B ha D ell).kept (Menu.tests e f) r n = chosen B A D (paint e ell f r endMap) := by
  ext a
  rw [Front.kept_iff,chosen,mem_filter]
  simp only [mem_univ,true_and,tests,receiver D e ell f r endMap]

theorem providers_eq :
    (tests B ha D ell).supply (Menu.tests e f) r n = providers B A D (paint e ell f r endMap) := by
  ext w
  rw [Front.supply_iff,chosen_eq B ha D e ell f r endMap,providers,mem_filter]
  simp only [mem_univ,true_and,tests]
  exact and_congr_right' (provider D e ell f r endMap (supplier B w) w.2.2)

variable [Fintype M] [Nonempty M]
def rows (order : List M) (seed : M) :=
  (tests B ha D ell).scan (Menu.tests e f) order seed n

theorem bounds {k : ℕ} (hf : Balanced f k) (hk : 2 ≤ k) (order : List M) (seed : M)
    (all : ∀ m, m ∈ order) :
    let R := rows B ha D e ell f order seed
    let P := paint e ell f R endMap
    let v := ∑ x ∈ A, (Windows.tensor B.windows x).views
    let w := A.card * (Fintype.card (Word T I))^s * (Fintype.card E)^s
    (chosen B A D P).card * p^n ≤ 8^n * v ∧
    (providers B A D P).card * p^(2*n) ≤
      8^n * (w+n*(v*(Fintype.card E)^s*p^(2*n))) := by
  have h := (tests B ha D ell).final_bounds _ order seed (Menu.tests_uniform e hf hk) all
  dsimp only at h
  rw [chosen_eq B ha D e ell f _ endMap,providers_eq B ha D e ell f _ endMap] at h
  simp only [Fintype.card_prod,visible_card B,Fintype.card_fun,Fintype.card_fin,
    Event,Words,Fintype.card_coe] at h
  simpa only [rows,Word,Fintype.card_prod,Fintype.card_fun,mul_assoc] using h

end BOne.Screen
