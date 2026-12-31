import DD.Late.Rent
import DD.Late.Access
namespace DD.Late
open KSum Finset Budget Price Clock
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {f : Finset V → ℝ} {X : Finset V} {v : V} {t : BTree V} {k : ℕ}
  {H l δ' C M : ℝ}

structure Route (A : World V ι) (X : Finset V) (v : V)
    (t : BTree V) (f : Finset V → ℝ) (H : ℝ) (k : ℕ) : Prop where
  receiver : A.Region t
  marked : v ∈ A.U
  covered : X ⊆ A.U
  nonempty : X.Nonempty
  kind : shape k
  safe : A.Saving f H
  holds : ∀ l, Supports X f v (sites t l) l

namespace Route
variable (h : Route A X v t f H k)
include h
theorem k1 : 1 ≤ k := by rcases h.kind with rfl|rfl <;> decide
theorem k4 : k ≤ 4 := by rcases h.kind with rfl|rfl <;> decide

theorem strip_pay {l : ℝ} (hl : 0 < l) :
    max 0 (Price.δ-I (A.μ X))*upto (space t) l + cutInterest A k v t (A.μ X) l +
       max 0 (extra A t k l - Δ (A.μ X)) ≤ A.cutback f (allocation (A.μ X)) l := by
  rcases le_or_gt l (space t) with le|lo
  · rw [upto,ite_eq_left le,mul_one]
    exact (h.holds l).grant h.safe hl h.covered h.nonempty h.marked h.kind
      (spots h.receiver _) ((attended ..).mpr le)
  · rw [upto,ite_eq_right lo.not_ge,mul_zero,unvisited _ _ lo,
      (interest_bound h.kind h.receiver h.marked (A.μ X)).edge _ hl lo,
      max_eq_left (sub_nonpos.mpr (Δ_pos _)),zero_add,zero_add]
    exact le_min (le_max_left ..) (h.safe.bound hl).1

theorem gross :
    max 0 (Price.δ-I (A.μ X))*space t + width (cutInterest A k v t (A.μ X)) +
      width (fun l => max 0 (extra A t k l - Δ (A.μ X))) ≤
      A.bank f (allocation (A.μ X)) := by
  have z := (space_bounds h.receiver.legal).1
  let m := A.μ X
  let B := cutInterest A k v t m
  let Z (l : ℝ) := max 0 (extra A t k l-Δ m)
  have R := safe_extra h.receiver h.k1 h.k4
  have Rz : Budget.Bound Z (space t) s := by
    refine ⟨?_,fun y hy => ⟨le_max_left ..,max_le s_bounds.1.le
      ((sub_le_self _ (Δ_pos _)).trans (R.le hy))⟩⟩
    intro y hy gt
    dsimp only [Z];rw [R.edge y hy gt,max_eq_left (sub_nonpos.mpr (Δ_pos _))]
  have B0 := interest_bound h.kind h.receiver h.marked m
  have E := (((Budget.Bound.bar (space t)).scale
    (le_max_left (0:ℝ) (Price.δ-I m))).add B0).add Rz
  have out : Budget.Bound (A.cutback f (allocation m)) H (allocation m) := by
    have u : 0 ≤ allocation m := le_max_left ..
    refine ⟨?_,fun l hl => ⟨le_min u (h.safe.bound hl).1,min_le_left ..⟩⟩
    intro l hi lo
    rw [World.cutback,h.safe.beyond lo,min_eq_right u]
  have e := E.compare out (fun _ h0 => h.strip_pay h0)
  rw [Lin.add,Lin.add,Lin.mul,paid_upto z] at e
  exact e

theorem allowed (d : 0 ≤ δ') (m : 0 ≤ M) (enough : t.near ≤ M+δ')
    (u : 0 ≤ C) :
    max 0 (Price.δ-I (A.μ X))*space t + bothRent A k v t δ' + part A t k C ≤
      A.bank f (allocation (A.μ X)) + Δ (A.μ X)/3*M + Δ (A.μ X)*C := by
  have G := h.gross
  have D := room h.kind h.receiver h.marked d m enough (A.μ X)
  let n := A.μ X
  let Z (l : ℝ) := max 0 (extra A t k l-Δ n)
  have R := safe_extra h.receiver h.k1 h.k4
  have Rz : Budget.Bound Z (space t) s := by
    refine ⟨?_,fun y hy => ⟨le_max_left ..,max_le s_bounds.1.le
      ((sub_le_self _ (Δ_pos _)).trans (R.le hy))⟩⟩
    intro y hy gt
    dsimp only [Z];rw [R.edge y hy gt,max_eq_left (sub_nonpos.mpr (Δ_pos _))]
  have e : part A t k C ≤ width Z + Δ n*C := by
    rw [show Δ n*C = width (fun l => Δ n * upto C l) by rw [Lin.mul,paid_upto u], ←Lin.add,part]
    apply (R.cut C).compare (Rz.add ((Budget.Bound.bar C).scale (Δ_pos _)))
    intro y _
    by_cases le : y ≤ C
    · rw [Simple.strip,upto,ite_eq_left le,ite_eq_left le,mul_one]
      exact sub_le_iff_le_add.mp (le_max_right ..)
    · rw [Simple.strip,upto,ite_eq_right le,ite_eq_right le,mul_zero,add_zero]
      exact le_max_left ..
  dsimp only [Z,n] at e
  linarith only [e,D,G]

theorem whole (d : 0 ≤ δ') (m : 0 ≤ M) (enough : t.near ≤ M+δ')
    (small : I (A.μ X) ≤ Price.δ) :
    (Price.δ-I (A.μ X))*space t + bothRent A k v t δ' + bulk A t k ≤
      A.bank f (allocation (A.μ X)) := by
  have e := h.allowed d m enough (space_bounds h.receiver.legal).1
  have eq : Simple.strip (extra A t k) (space t) = extra A t k := by
    funext l
    rw [Simple.strip];split
    · rfl
    · exact (unvisited _ _ (lt_of_not_ge ‹_›)).symm
  rw [part,eq,max_eq_right (sub_nonneg.mpr small),Δ,max_eq_left (sub_nonpos.mpr small)] at e
  simpa only [bulk,zero_div,zero_mul,add_zero] using e

end Route
end
end DD.Late
