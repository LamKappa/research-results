import RP.SF165.Supply.Prices

/-! Settling conflicting claims. Holding a replacement can displace
other ordinary claims, including base claims, but never another
replacement. The triggering row then receives its actual public award. -/
namespace R65.Supply
noncomputable section
open Finset R67
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P Q : Finset E} {h : History E} {s w : Mask D → ℚ} {τ : ℚ}
    {i j z : Mask D} {d : D} {Z : Finset (Mask D)} {m : Mask D → Option D}

def silent (m : Option D) (i : Mask D) : Prop := match m with
  | none => True
  | some d => i d=0

def paidRows (Z : Finset (Mask D)) (w : Mask D → ℚ) := Z.filter fun i => 0 < w i

def keep (Z : Finset (Mask D)) (w : Mask D → ℚ) (m : Mask D → Option D) :=
  (paidRows Z w).filter fun j => ∀ i ∈ paidRows Z w,i ≠ j → silent (m i) j

def plainRows (Z : Finset (Mask D)) (w : Mask D → ℚ) (m : Mask D → Option D) :=
  (keep Z w m).filter fun i => m i = none

def conflict (Z : Finset (Mask D)) (w : Mask D → ℚ) (m : Mask D → Option D) (i : Mask D) :=
  (paidRows Z w).filter fun j => i ≠ j ∧ ¬silent (m i) j

structure Provisional (g : Net V E D) (P : Finset E) (h : History E)
    (s : Mask D → ℚ) (τ : ℚ) (Z : Finset (Mask D))
    (w : Mask D → ℚ) (m : Mask D → Option D) : Prop where
  subset : Z ⊆ g.labels P h
  ceiling : ∀ i ∈ Z,w i ≤ awards g P h s τ i
  extra : ∀ i ∈ Z, ∀ d, m i=some d → i d≠0 ∧ flexible g P h s i ∧
    w i ≤ alternate g P h s τ i

theorem keep_sub : keep Z w m ⊆ Z := (filter_subset ..).trans (filter_subset ..)
theorem keep_pos (hi : i ∈ keep Z w m) : 0 < w i :=
  (mem_filter.mp (mem_filter.mp hi).1).2

omit [Fintype D] in
theorem positive_total (Z : Finset (Mask D)) (w : Mask D → ℚ) :
    ∑ i ∈ Z,w i ≤ ∑ i ∈ paidRows Z w,w i := by
  rw [paidRows,sum_filter]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  next h => exact le_of_not_gt h

namespace Provisional
variable (a : Provisional g P h s τ Z w m)
include a

theorem keep_alternative (hh : g.Progress P g.cost h)
    (hi : i ∈ paidRows Z w) (hx : m i = some d) : i ∈ keep Z w m := by
  refine mem_filter.mpr ⟨hi,?_⟩
  intro j hj hne
  cases he : m j with
  | none => trivial
  | some e =>
    obtain ⟨hd,hp,_⟩ := a.extra i (mem_filter.mp hi).1 d hx
    obtain ⟨hd',hp',_⟩ := a.extra j (mem_filter.mp hj).1 e he
    have hi' := a.subset (mem_filter.mp hi).1
    have hj' := a.subset (mem_filter.mp hj).1
    change i e=0
    by_contra hn
    exact hne (Net.exclusive hh hj' hi' ((Pricing.preferred hh hj').mp hp'.1)
      ((Pricing.preferred hh hi').mp hp.1) hd' hn)

theorem single (hh : g.Progress P g.cost h) (hs : Stated g P h s) (ht : 0 ≤ τ)
    (hi : i ∈ keep Z w m) :
    w i + (∑ j ∈ conflict Z w m i,w j) ≤ awards g P h s τ i := by
  have hir := keep_sub hi
  cases hm : m i with
  | none =>
    have he : conflict Z w m i=∅ := by simp [conflict,hm,silent]
    rw [he,sum_empty,add_zero]
    exact a.ceiling i hir
  | some d =>
    obtain ⟨hd,hp,hw⟩ := a.extra _ hir d hm
    have hi' := a.subset hir
    have hv := Pricing.other_mentions hh hi' hp.1 hd
    have hsub : conflict Z w m i ⊆ (g.labels P h).filter (fun j => i≠j ∧ j d≠0) := by
      intro j hj
      obtain ⟨hj,hne,hc⟩ := mem_filter.mp hj
      rw [hm] at hc
      exact mem_filter.mpr ⟨a.subset (mem_filter.mp hj).1,hne,hc⟩
    have hz : (∑ j ∈ conflict Z w m i,w j) ≤ chargeBack g P h i := by
      unfold chargeBack
      have hsum := sum_le_sum_of_subset_of_nonneg (f:=g.publicTime P h) hsub
        (fun _ _ _ => g.public_nn ..)
      apply le_trans _ (mul_le_mul_of_nonneg_left (hsum.trans hv)
        (by norm_num [Cfg.phys,Cfg.R] : 0 ≤ Cfg.phys*Cfg.R))
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := (mem_filter.mp (mem_filter.mp hj).1).1
      exact (a.ceiling _ hj').trans (cap_bound (g.public_nn ..) (hs _ (a.subset hj')).2 ht)
    exact (add_le_add hw hz).trans (restore ht ((keep_pos hi).trans_le hw))

theorem compensate (hh : g.Progress P g.cost h) (hs : Stated g P h s) (ht : 0 ≤ τ) :
    ∑ i ∈ Z,w i ≤ ∑ i ∈ keep Z w m,awards g P h s τ i := by
  apply (positive_total Z w).trans
  apply le_trans _ (sum_le_sum fun _ hi => a.single hh hs ht hi)
  rw [sum_add_distrib]
  have hsub : keep Z w m ⊆ paidRows Z w := filter_subset ..
  rw [← sum_sdiff hsub,add_comm]
  apply add_le_add le_rfl
  unfold conflict
  simp only [sum_filter]
  rw [sum_comm (s:=keep Z w m)]
  have nn (j : Mask D) (hj : j ∈ paidRows Z w) :
      ∀ i ∈ keep Z w m,0 ≤ (if i ≠ j ∧ ¬silent (m i) j then w j else 0) := by
    intro i _
    split
    · exact (mem_filter.mp hj).2.le
    exact le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show paidRows Z w \ keep Z w m ⊆ paidRows Z w from sdiff_subset)
    (fun j hj _ => sum_nonneg (nn _ hj)))
  apply sum_le_sum
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have hn : ¬ ∀ i ∈ paidRows Z w,i ≠ j → silent (m i) j :=
    fun h => hj' (mem_filter.mpr ⟨hj,h⟩)
  push Not at hn
  obtain ⟨i,hi,hne,hbad⟩ := hn
  have hkept : i ∈ keep Z w m := by
    cases he : m i with
    | none => rw [he] at hbad; exact (hbad trivial).elim
    | some d => exact a.keep_alternative hh hi he
  have hx := single_le_sum (nn j hj) hkept
  rw [ite_eq_left (show i ≠ j ∧ ¬silent (m i) j from ⟨hne,hbad⟩)] at hx
  exact hx

theorem plain_vector (hz : z ∈ rows id (keep Z w m))
    (ht : ∀ i ∈ keep Z w m,silent (m i) z) :
    z ∈ rows id (plainRows Z w m) := by
  obtain ⟨c,hc⟩ := mem_rows_iff.mp hz
  refine mem_rows_iff.mpr ⟨c,?_⟩
  refine (sum_subset (show plainRows Z w m ⊆ keep Z w m from filter_subset ..) ?_).trans hc
  intro i hi hn
  cases hm : m i with
  | none => exact (hn (mem_filter.mpr ⟨hi,hm⟩)).elim
  | some d =>
    have hd := (a.extra i (keep_sub hi) d hm).1
    have hd' := ht i hi
    rw [hm] at hd'
    change z d=0 at hd'
    rw [←hc,sum_apply,sum_eq_single_of_mem i hi] at hd'
    · simp only [Pi.smul_apply,id_eq,smul_eq_mul] at hd'
      rw [(mul_eq_zero.mp hd').resolve_right hd,zero_smul]
    intro j hj hne
    have h0 := (mem_filter.mp hj).2 i (mem_filter.mp hi).1 (Ne.symm hne)
    rw [hm] at h0
    change j d=0 at h0
    simp only [Pi.smul_apply,id_eq,h0,smul_zero]

theorem detects (hv : Lift.detects g P Q (rows id (plainRows Z w m)))
    (h₁ : ∀ i ∈ keep Z w m,∀ d,m i=some d →
      g.walk (P ∪ Q) (g.ask d).1 (g.ask d).2) :
    Lift.detects g P Q (rows id (keep Z w m)) := by
  intro l hp hq hz
  apply hv l hp hq
  apply a.plain_vector hz
  intro i hi
  cases he : m i with
  | none => trivial
  | some d =>
    exact sub_eq_zero.mpr (g.walk_const (h₁ i hi _ he) (g.closed_union.mpr ⟨hp,hq⟩))

end Provisional

variable [QCode V] [QCode D] [DecidableEq D]

/-- Canonical realized masks are recomputed after the collateral claims
are removed. There are no virtual names in this physical order. -/
def order (g : Net V E D) (P Q : Finset E) (Z : Finset (Mask D))
    (w : Mask D → ℚ) (m : Mask D → Option D) : Pricing.Order E D :=
  let A := keep Z w m
  ⟨Cycles.reduced g P Q A,A,g.bill Q⟩

theorem settle (hh : g.Progress P g.cost h) (hs : Stated g P h s) (ht : 0 ≤ τ)
    (a : Provisional g P h s τ Z w m)
    (h₁ : Cfg.phys*g.bill Q < ∑ i ∈ Z,w i)
    (hv : Lift.detects g P Q (rows id (keep Z w m))) :
    Successful g P h Cfg.phys (awards g P h s τ) (order g P Q Z w m) := by
  have h₂ := h₁.trans_le (a.compensate hh hs ht)
  have hn : (keep Z w m).Nonempty := by
    by_contra hz
    rw [not_nonempty_iff_eq_empty.mp hz,sum_empty] at h₂
    exact h₂.not_ge (mul_nonneg phys_pos.le (g.bill_nn _))
  have hc := Cycles.covers (Lift.full_ok g P Q (keep Z w m) hv)
  exact ⟨⟨rfl,rfl,keep_sub.trans a.subset,hn,hc⟩,
    fun _ hi => (keep_pos hi).trans_le (a.ceiling _ (keep_sub hi)),h₂⟩

end
end R65.Supply
