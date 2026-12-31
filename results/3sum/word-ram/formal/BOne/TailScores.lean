import BOne.Expand

/-!
Every partial tail trial has the same two-key form as the final one.
The right view still encodes the target at the same receiver site.
No match expansion is required by the identity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne
open Word3.Rank Finset

def clip {p n : ℕ} (t : ℕ) : Dig p n →+ Dig p n where
  toFun v i := if i.val < t then v i else 0
  map_zero' := by funext i; simp
  map_add' a b := by funext i;simp [ite_add_ite]

theorem clipped {p n t : ℕ} {x y : Dig p n} :
    clip t x = clip t y ↔ ∀ i, i.val < t → x i = y i := by
  constructor
  · intro h i hi
    simpa [clip,hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i.val < t
    · simp [clip,hi,h i hi]
    · simp [clip,hi]

namespace Screen
variable {T I G H E U C K M : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [Fintype T] [Fintype E] [Fintype H]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C] [AddCommGroup K]
  {L : Layout T I G} {s p n d : ℕ} [Fact p.Prime]
  (B : Block L H E U) {A : Finset (Fin s → G)}
  (D : Input H E U C s) (P : Paint H E U C s)
  (e : Color H E U s ≃+ Dig p d) (ell : C ≃+ Dig p n)
  (f : M → Row p d) (r : Fin n → M)

def projection (D : Input H E U C s) (φ : C →+ K) : Input H E U K s where
  F x := ((D.F x).1, φ (D.F x).2)
  G x := ((D.G x).1, φ (D.G x).2)
  D x := ((D.D x).1, φ (D.D x).2)
  A := D.A
  B := D.B

def restrictTail (P : Paint H E U C s) (φ : C →+ K) : Paint H E U K s where
  linear := P.linear
  offset := P.offset
  last := φ.comp P.last

def take (ell : C ≃+ Dig p n) (t : ℕ) := (clip t).comp ell.toAddMonoidHom

omit [Fintype H] in
theorem clipped_pool (t : ℕ) :
    Tail.survive (providers B A D P) (diff B e) (demand B D ell) f r t =
      hits B A (projection D (take ell t))
        (restrictTail (replace P (linearTail e ell f r)) (take ell t)) := by
  let φ := take ell t
  let g := linearTail e ell f r
  let D' := projection D φ
  let Q := restrictTail (replace P g) φ
  ext w
  let q := supplier B w
  let u := before B w
  let y := (q.2,w.2.2)
  let x := q.1.1-y
  let h := (D.D u.1.1).2 - ((D.F x).2 + (D.G y).2)
  have hd : diff B e w ≠ 0 ↔ q ≠ u := by
    unfold diff;rw [ne_eq,map_eq_zero_iff _ e.injective,sub_eq_zero]
  simp only [Tail.survive,Tail.pool,hits,mem_filter,hd]
  change (w ∈ providers B A D P ∧ q ≠ u) ∧
      Front.matchesTo (fun m => f m) r t (e (q-u)) (ell h) ↔
      w ∈ providers B A D P ∧ q ≠ u ∧ D'.left Q x + D'.right Q y = D'.field Q u
  have hx : Front.matchesTo (fun m => f m) r t (e (q-u)) (ell h) ↔
      φ (g (q-u)) = φ h := by
    change _ ↔ clip t (ell (ell.symm _)) = clip t (ell h)
    rw [AddEquiv.apply_symm_apply,clipped];rfl
  rw [hx]
  by_cases hw : w ∈ providers B A D P
  · have hf : D'.a Q x + D'.b Q y = q.1.2 := (mem_filter.mp hw).2.2
    have hl : D'.left Q x + D'.right Q y = φ (D.F x).2 + φ (D.G y).2 + φ (g q) :=
      D'.last_eq Q q.1.1 y q.1.2 hf
    rw [hl,and_assoc]
    have eq : φ (g (q-u)) = φ h ↔
        φ (D.F x).2 + φ (D.G y).2 + φ (g q) = φ (D.D u.1.1).2 + φ (g u) := by
      unfold h
      rw [map_sub,map_sub,map_sub,map_add,sub_eq_iff_eq_add,
        show φ (D.D u.1.1).2 - (φ (D.F x).2 + φ (D.G y).2) + φ (g u) =
          φ (D.D u.1.1).2 + φ (g u) - (φ (D.F x).2 + φ (D.G y).2) by abel,eq_sub_iff_add_eq']
    exact and_congr_right' (and_congr_right' eq)
  · simp [hw]

theorem score_by_keys (t : ℕ) :
    (Tail.survive (providers B A D P) (diff B e) (demand B D ell) f r t).card =
    ∑ x ∈ A, matchesFor B (projection D (take ell t))
        (restrictTail (replace P (linearTail e ell f r)) (take ell t)) x := by
  rw [clipped_pool,counted]

end Screen
end BOne
