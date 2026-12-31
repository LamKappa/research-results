import BOne.FrontActual
import BOne.Tail

/-! The tail menu is linear on the full point difference. Removing
coincident decoded points BEFORE every tail trial is essential. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000
open scoped Classical
namespace BOne.Screen
open Finset Word3.Rank BOne.Layout
variable {T I G H E U C M : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  {L : Layout T I G} {s p n d : ℕ} [Fact p.Prime]
  (B : Block L H E U) {A : Finset (Fin s → G)} (D : Input H E U C s)
  (e : Color H E U s ≃+ Dig p d) (ell : C ≃+ Dig p n)
  (f : M → Row p d) (r : Fin n → M)

def before (w : Event L E A) := decode B w.2.1

def diff (w : Event L E A) := e (supplier B w - before B w)

def demand (w : Event L E A) :=
  let q := supplier B w
  let y := (q.2,w.2.2)
  ell ((D.D (before B w).1.1).2 - ((D.F (q.1.1-y)).2 + (D.G y).2))

def linearTail : Color H E U s →+ C where
  toFun q := Menu.values ell (fun m => f m) r (e q)
  map_zero' := by
    simp only [Menu.values,map_zero]
    exact ell.symm.map_zero
  map_add' a b := by
    apply ell.injective
    simp only [Menu.values,map_add,AddEquiv.apply_symm_apply]
    rfl

def replace (P : Paint H E U C s) (g : Color H E U s →+ C) := {P with last := g}

variable [Fintype T] [Fintype E]

def hits (B : Block L H E U) (A : Finset (Fin s → G)) (D : Input H E U C s)
    (P : Paint H E U C s) :=
  (providers B A D P).filter fun w =>
    let q := supplier B w
    let y := (q.2,w.2.2)
    q ≠ before B w ∧ D.left P (q.1.1-y) + D.right P y = D.field P (before B w)

theorem pool_eq (P : Paint H E U C s) :
    Tail.survive (providers B A D P) (diff B e) (demand B D ell) f r n =
      hits B A D (replace P (linearTail e ell f r)) := by
  let g := linearTail e ell f r
  let Q := replace P g
  ext w
  let q := supplier B w
  let u := before B w
  let y := (q.2,w.2.2)
  let x := q.1.1-y
  have hdiff : diff B e w ≠ 0 ↔ q ≠ u := by
    unfold diff;rw [ne_eq,map_eq_zero_iff _ e.injective,sub_eq_zero]
  rw [Tail.survive,Tail.pool,hits,mem_filter,mem_filter,mem_filter,hdiff]
  change (w ∈ providers B A D P ∧ q ≠ u) ∧
    Front.matchesTo (fun m => f m) r n (e (q-u))
      (ell ((D.D u.1.1).2 - ((D.F x).2+(D.G y).2))) ↔
    w ∈ providers B A D P ∧ q ≠ u ∧ D.left Q x + D.right Q y = D.field Q u
  rw [Menu.all]
  have he : Menu.values ell (fun m => f m) r (e (q-u)) = g q - g u :=
    g.map_sub q u
  by_cases hw : w ∈ providers B A D P
  · have hf : D.a Q x + D.b Q y = q.1.2 := (mem_filter.mp hw).2.2
    have hl : D.left Q x + D.right Q y = (D.F x).2 + (D.G y).2 + g q :=
      D.last_eq Q q.1.1 y q.1.2 hf
    rw [he,hl,and_assoc]
    have h : g q - g u = (D.D u.1.1).2 - ((D.F x).2 + (D.G y).2) ↔
        (D.F x).2 + (D.G y).2 + g q = (D.D u.1.1).2 + g u := by
      rw [sub_eq_iff_eq_add]
      rw [show (D.D u.1.1).2 - ((D.F x).2 + (D.G y).2) + g u =
        (D.D u.1.1).2 + g u - ((D.F x).2 + (D.G y).2) by abel,eq_sub_iff_add_eq']
    exact and_congr_right' (and_congr_right' h)
  · simp [hw]

variable [Fintype M] [Nonempty M]
def chooseTail (B : Block L H E U) (A : Finset (Fin s → G)) (D : Input H E U C s)
    (P : Paint H E U C s)
    (e : Color H E U s ≃+ Dig p d) (ell : C ≃+ Dig p n)
    (f : M → Row p d) (order : List M) (seed : M) :=
  let rows := Tail.scan (providers B A D P) (diff B e) (demand B D ell) f order seed n
  replace P (linearTail e ell f rows)

theorem tail_bound {K : ℕ} (hf : Balanced f K) (hK : 1 ≤ K)
    (P : Paint H E U C s) (order : List M) (seed : M) (all : ∀ m, m ∈ order) :
    (hits B A D (chooseTail B A D P e ell f order seed)).card * p^n ≤
      8^n*(providers B A D P).card := by
  have h := Tail.bound (providers B A D P) (diff B e) (demand B D ell)
    f order seed hf hK all (j:=n) le_rfl
  dsimp only at h
  rw [pool_eq] at h
  exact h

end BOne.Screen
