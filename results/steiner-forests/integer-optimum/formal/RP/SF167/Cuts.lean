import RP.SF167.Replay

/-! The ordinary cut lower bound is proved on the current physical quotient
at every recursive call. No optimal dual or unknown partition is an input. -/
namespace R67.Net
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype E] (g : Net V E D)
variable {P Q H : Finset E} {x : E → ℚ}

structure Covers (P : Finset E) (x : E → ℚ) : Prop where
  nn : ∀ i, 0 ≤ x i
  cut : ∀ l : V → Bit, g.closed P l → g.sig l ≠ 0 →
    1 ≤ ∑ e, g.cap l e * x e

def paidBits (H : Finset E) (e : E) : ℚ := if e ∈ H then 1 else 0
def value (x : E → ℚ) := ∑ e, g.cost e * x e

omit [DecidableEq E] in
theorem covers_mono (hc : g.Covers P x) (h : P ⊆ Q) : g.Covers Q x :=
  ⟨hc.nn,fun l hl => hc.cut l (fun i hi => hl i (h hi))⟩

theorem covers_same (hc : g.Covers P x) (h : g.partitionEq P Q) : g.Covers Q x :=
  ⟨hc.nn,fun l hl => hc.cut l ((g.closed_equiv h l).mpr hl)⟩

omit [Fintype E] in
theorem crosses (h : g.completes P H) {l : V → Bit} (hp : g.closed P l) (hd : g.sig l ≠ 0) :
    ∃ i ∈ H, g.jump l i ≠ 0 := by
  by_contra! hn
  apply hd
  apply g.serves_iff.mp h
  exact g.closed_union.mpr ⟨hp,fun i hi => sub_eq_zero.mp (hn i hi)⟩

omit [Fintype E] [DecidableEq E] in
theorem witness_cross {l : V → Bit} (h : ¬g.closed H l) : ∃ i ∈ H, g.jump l i ≠ 0 := by
  unfold closed at h
  push Not at h
  obtain ⟨i,hi,neq⟩ := h
  exact ⟨i,hi,sub_ne_zero.mpr neq⟩

omit [Fintype E] [DecidableEq E] in
theorem cap_one {l : V → Bit} (h : ¬g.closed H l) : 1 ≤ ∑ i ∈ H, g.cap l i := by
  obtain ⟨i,hi,hn⟩ := g.witness_cross h
  exact (show 1 ≤ g.cap l i by simp [cap,hn]).trans
    (single_le_sum (f:=g.cap l) (fun j _ => g.cap_nn l j) hi)

theorem covers_true (h : g.completes P H) : g.Covers P (paidBits H) := by
  constructor
  · intro i; unfold paidBits; split <;> norm_num
  · intro l hl hn
    have hc : ¬g.closed H l := fun hh => hn (g.serves_iff.mp h _ (g.closed_union.mpr ⟨hl,hh⟩))
    simpa [paidBits,mul_ite,← sum_filter] using g.cap_one hc

theorem value_true (H : Finset E) : g.value (paidBits H) = g.bill H := by
  simp only [value,bill,paidBits,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter]

omit [DecidableEq E] in
theorem free_project (h : g.Covers ∅ x) : g.Covers g.free x :=
  g.covers_mono h (empty_subset _)

theorem free_lift (h : g.Covers g.free x) :
    ∃ y, g.Covers ∅ y ∧ g.value y = g.value x := by
  let y := fun e => if e ∈ g.free then (1:ℚ) else x e
  have yn : ∀ i, 0 ≤ y i := fun i => by unfold y; split <;> simp [h.nn]
  refine ⟨y,⟨yn,?_⟩,?_⟩
  · intro l _ hd
    by_cases hl : g.closed g.free l
    · apply (h.cut l hl hd).trans
      apply sum_le_sum
      intro i _
      unfold y
      split
      next hi => simp [cap,jump,hl _ hi]
      next => exact le_rfl
    · obtain ⟨i,hi,hj⟩ := g.witness_cross hl
      have he : 1 = g.cap l i * y i := by simp [cap,hj,y,hi]
      exact he.trans_le (single_le_sum (f:=fun e => g.cap l e * y e)
        (fun j _ => mul_nonneg (g.cap_nn l j) (yn j)) (mem_univ i))
  · unfold value
    apply sum_congr rfl
    intro i _
    unfold y
    split
    next hi => simp [(g.in_free i).mp hi]
    next => rfl

variable [DecidableEq V] [Fintype V]
theorem load_cover (h : g.Covers P x) :
    ((g.active P).card:ℚ) ≤ ∑ i, g.load P i * x i := by
  simp only [load,sum_mul]
  rw [sum_comm]
  have hh := sum_le_sum (s:=g.active P) (fun _ hs =>
    h.cut _ (g.active_closed hs) (g.active_need hs))
  simpa using hh

theorem vol_cover {w : E → ℚ} {h : History E} (hh : g.Progress P w h)
    (hw : ∀ i, 0 ≤ w i) (hc : g.Covers P x) :
    g.volume h P ≤ ∑ e, w e * x e := by
  induction hh with
  | done _ =>
    rw [volume]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (hc.nn i)
  | @tick P w e t h _ _ ht _ hsafe _ ih =>
    rw [volume]
    have h0 := ih hsafe (g.covers_mono hc (subset_insert _ _))
    have h1 := mul_le_mul_of_nonneg_left (g.load_cover hc) ht
    simp only [updated,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum] at h0
    linarith only [h0,h1]

theorem y_cover (hg : g.possible) (es : List E) (hall : ∀ i, i ∈ es)
    (hc : g.Covers P x) : g.ordinaryY es P ≤ g.value x :=
  g.vol_cover (g.ordinary_spec hg es hall P) g.nn hc

theorem y_lower (hg : g.possible) (es : List E) (hall : ∀ i, i ∈ es) (P : Finset E) :
    g.ordinaryY es P ≤ g.opt P := by
  obtain ⟨F,hf,_,he⟩ := g.opt_cert hg P
  exact (g.y_cover hg es hall (g.covers_true hf.1)).trans_eq ((g.value_true _).trans he)

theorem y_nonneg (hg : g.possible) (es : List E) (hall : ∀ i, i ∈ es) (P : Finset E) :
    0 ≤ g.ordinaryY es P := by
  linarith only [(g.ordinaryUpper hg es hall P).2,g.bill_nn (g.ordinaryOut es P)]

theorem ordinary_two (hg : g.possible) (es : List E) (hall : ∀ i, i ∈ es) (P : Finset E) :
    g.completes P (g.ordinaryOut es P) ∧ g.bill (g.ordinaryOut es P) ≤ 2*g.opt P := by
  obtain ⟨hf,hu⟩ := g.ordinaryUpper hg es hall P
  exact ⟨hf.serves,hu.trans (mul_le_mul_of_nonneg_left (g.y_lower hg es hall P) (by norm_num))⟩

theorem ordinary_cut (hg : g.possible) (es : List E) (hall : ∀ i, i ∈ es)
    (hc : g.Covers P x) :
    g.completes P (g.ordinaryOut es P) ∧ g.bill (g.ordinaryOut es P) ≤ 2*g.value x := by
  obtain ⟨hf,hu⟩ := g.ordinaryUpper hg es hall P
  exact ⟨hf.serves,hu.trans (mul_le_mul_of_nonneg_left (g.y_cover hg es hall hc) (by norm_num))⟩

end
end R67.Net
