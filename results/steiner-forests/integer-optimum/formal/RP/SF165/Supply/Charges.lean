import RP.SF165.Supply.Frame

/-! Residual charging first uses unused physical exits. Only the rest
is assigned in the common capacity test. -/
namespace R65.Supply.Transport
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize prec prec_pos prec_eq ε p p_pos
open R67.Era (word sumOver sums nonnegative_sum)
open R67.Net (tag)
open scoped Classical
variable {V E D E₀ D₀ : Type} [DecidableEq V] [Fintype V]
    [DecidableEq E] [DecidableEq E₀] [DecidableEq D] [Fintype D₀]
    {o : Net V E₀ D₀} {T : Finset (Era V E₀)}
    {g : Net V E D} {F H : Finset E} {y : Mask D₀ → ℚ}
    {i j : Mask D₀} {I I' c : Finset (Mask D₀)}
    {U S : Finset V} {x v z : V} {e e₁ e₂ : E} {d : D} {r : Era V E₀}

namespace Frame
variable (a : Frame o T g F y)

open Convey

theorem split_bill (r : Era V E₀) (I : Finset (Mask D₀)) (U : Finset V) :
    ∑ e ∈ F,a.piece I r U e=a.claimCost I r U := by
  rcases a.or_zero I r U with ht|hz
  · have hpos : (0:ℚ) < (a.labelEdges I U).card := by
      exact_mod_cast (a.enough (r:=r) ht).1
    have he : F.filter (fun e => e ∈ a.labelEdges I U)=a.labelEdges I U := by
      ext e
      exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp (a.label_sub ht h)).1)
    simp only [piece,←sum_filter,he,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hpos.ne'
  simp [piece,hz]

theorem basic_width (r : Era V E₀) (I : Finset (Mask D₀)) (U : Finset V) (e : E) :
    0 ≤ a.piece I r U e ∧ a.piece I r U e ≤
      Cfg.phys*(if a.enabled U then g.cap (tag U) e else 0) := by
  have h₀ : 0 ≤ Cfg.phys*(if a.enabled U then g.cap (tag U) e else 0) :=
    mul_nonneg phys_pos.le (by split; exact g.cap_nn ..; exact le_rfl)
  rcases a.or_zero I r U with ht|hz
  · unfold piece
    split
    next he =>
      have h₁ := (mem_filter.mp (a.label_sub ht he)).2
      rw [ite_eq_left ht.enabled,R67.Net.cap,ite_eq_right h₁,mul_one]
      have hp := a.enough (r:=r) ht
      have ha : 0 < (↑(a.labelEdges I U).card:ℚ) := by exact_mod_cast hp.1
      exact ⟨div_nonneg (a.claim_bound ..).1 (Nat.cast_nonneg _),
        (div_le_iff₀ ha).mpr (hp.2.trans_eq (mul_comm ..))⟩
    exact ⟨le_rfl,h₀⟩
  simpa only [piece,hz,zero_div,ite_self] using And.intro le_rfl h₀

theorem dormant (he : e ∉ a.goods I) : a.receipt I e=0 := by
  unfold receipt sumOver
  apply sum_eq_zero
  intro r _
  apply sum_eq_zero
  intro U _
  dsimp only
  apply mul_eq_zero_of_left
  rcases a.or_zero I r U with ht|hz
  · exact ite_eq_right fun h => he (a.cash_cross ht h)
  simp [piece,hz]

theorem affordable (c : Finset (Mask D₀)) (e : E) :
    0 ≤ a.receipt c e ∧ a.receipt c e ≤ Cfg.phys*g.cost e := by
  refine ⟨nonnegative_sum (fun r _ U _ => (a.basic_width r c U e).1),?_⟩
  by_cases he : e ∈ F
  · have hu : a.receipt c e ≤
        sumOver o T (fun _ U => Cfg.phys*(if a.enabled U then g.cap (tag U) e else 0)) :=
      sums fun r _ U _ => (a.basic_width r c U e).2
    apply hu.trans
    simp only [sumOver,mul_assoc,←mul_sum]
    exact mul_le_mul_of_nonneg_left (a.physical e he) phys_pos.le
  rw [a.dormant (fun h => he (a.sub _ h))]
  exact mul_nonneg phys_pos.le (g.nn _)

theorem sources (c : Finset (Mask D₀)) (I : Finset (Mask D₀)) :
    (∑ i ∈ I,a.source c i) = a.worth c I := by
  unfold source worth sumOver
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [←sum_mul,sum_ite_eq]

theorem source_bounds (c : Finset (Mask D₀)) (hi : i ∈ a.entries) :
    0 ≤ a.source c i ∧
    a.source c i ≤ y i := by
  constructor
  · apply nonnegative_sum
    intro r _ U _
    split
    · exact (a.claim_bound c r U).1
    · exact le_rfl
  apply le_trans _ (a.budget i hi)
  apply sums
  intro r _ U _

  split
  · exact (a.claim_bound c r U).2
  · exact le_rfl
def touched (i : Mask D₀) (e : E) :=
  e ∈ F ∧ ∃ x z,a.admitsSide i x ∧ g.edgeEnd e z ∧
    g.within x z (window*y i)

def chip (i : Mask D₀) (e : E) :=
  if a.touched i e then min (g.cost e) (window*y i) else 0

def quota (c : Finset (Mask D₀)) (i : Mask D₀) (e : E) :=
  (if g.cost e ≤ a.chip i e then a.receipt c e else 0) + Cfg.ε*a.chip i e

def clipped (I : Finset (Mask D₀)) (e : E) := top (a.chip) I e
def inner (I : Finset (Mask D₀)) :=
  (F).filter fun e => g.cost e≤a.clipped I e

omit [DecidableEq D] in
theorem chip_bounds (i : Mask D₀) (e : E) :
    0 ≤ a.chip i e ∧ a.chip i e ≤ g.cost e ∧
      a.chip i e ≤ window*y i := by
  have h₁ := g.nn e
  have h₂ := mul_nonneg wide.le (a.nn i)
  unfold chip
  split
  · exact ⟨le_min h₁ h₂,min_le_left ..,min_le_right ..⟩
  · exact ⟨le_rfl,h₁,h₂⟩

theorem quota_bounds (c : Finset (Mask D₀)) (i : Mask D₀) (e : E) :
    0 ≤ a.quota c i e ∧
     a.quota c i e ≤ a.receipt c e+Cfg.ε*g.cost e ∧
     a.quota c i e ≤ (Cfg.phys+Cfg.ε)*a.chip i e := by
  obtain ⟨hn,hl,_⟩ := a.chip_bounds i e
  obtain ⟨h1,h2⟩ := a.affordable c e
  have hv := mul_le_mul_of_nonneg_left hl Cfg.ε_pos.le
  have hz := mul_nonneg Cfg.ε_pos.le hn
  rw [quota]
  split
  next hh =>
    exact ⟨add_nonneg h1 hz,by linarith only [hv],by
      linarith only [h2,mul_le_mul_of_nonneg_left hh phys_pos.le]⟩
  next => exact ⟨add_nonneg le_rfl hz,by linarith only [hv,h1],
    by linarith only [mul_nonneg phys_pos.le hn]⟩

omit [DecidableEq D] in
theorem visible_length (hi : i ∈ I) (ht : a.touched i e₁)
    (he : e₁ ∈ F) (hf : e₁ ∉ a.inner I) :
    window*y i ≤ a.clipped I e₁ := by
  have ha : a.clipped I e₁ < g.cost e₁ :=
    lt_of_not_ge fun h' => hf (mem_filter.mpr ⟨he,h'⟩)
  have hx : a.chip i e₁ ≤ a.clipped I e₁ := dominates hi
  rw [chip,ite_eq_left ht] at hx
  exact (min_le_iff.mp hx).resolve_left ha.not_ge

omit [DecidableEq D] in
theorem clipped_nn (I : Finset (Mask D₀)) (e : E) :
    0 ≤ a.clipped I e := Convey.positive ..

omit [DecidableEq D] in
theorem clipped_le (I : Finset (Mask D₀)) (e : E) :
    a.clipped I e ≤ g.cost e :=
  Convey.maximum (g.nn e) (fun i _ => (a.chip_bounds i e).2.1)

omit [DecidableEq D] in
theorem solid (he : e₁ ∈ a.inner I) :
    a.clipped I e₁ = g.cost e₁ :=
  le_antisymm (a.clipped_le ..) (mem_filter.mp he).2

theorem under_peak (c : Finset (Mask D₀)) (I : Finset (Mask D₀)) (e : E) :
    (if e ∈ a.inner I then a.receipt c e else 0)+Cfg.ε*a.clipped I e ≤
      top (a.quota c) I e := by
  rcases (a.clipped_nn I e).eq_or_lt with he|hp
  · have h0 : (if e ∈ a.inner I then a.receipt c e else 0) ≤ 0 := by
      split
      next h =>
        apply (a.affordable c e).2.trans
        rw [←a.solid h,←he,mul_zero]
      next => exact le_rfl
    rw [←he,mul_zero,add_zero]
    exact h0.trans (Convey.positive ..)
  obtain ⟨i,hi,he⟩ := attained (f:=fun i => a.chip i e) hp
  change a.chip i e=a.clipped I e at he
  apply le_trans _ (dominates (f:=fun i => a.quota c i e) hi)
  rw [quota,he]
  apply add_le_add_left
  split
  next h => rw [ite_eq_left (mem_filter.mp h).2]
  next => split;exact (a.affordable ..).1;exact le_rfl

theorem all_peaks (c : Finset (Mask D₀)) (I : Finset (Mask D₀)) :
    (∑ e ∈ a.inner I,a.receipt c e)+
      Cfg.ε*(∑ e ∈ F,a.clipped I e) ≤
    ∑ e ∈ F,top (a.quota c) I e := by
  have hv := sum_le_sum (s:=F) fun e _ => a.under_peak c I e
  have he : (F).filter (fun e => e ∈ a.inner I)=a.inner I := by
    ext e
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp h).1)
  rwa [sum_add_distrib,←mul_sum,←sum_filter,he] at hv
def pendingFunds (I : Finset (Mask D₀)) (v : V) :=
  ∑ e ∈ F \ a.inner I, if g.edgeEnd e v then a.clipped I e else 0

def purse (I : Finset (Mask D₀)) (H : Finset E) (v : V) :=
  2*g.supportCash H v + a.pendingFunds I v

def frames (I : Finset (Mask D₀)) (H : Finset E) :=
  g.forest H ∧ H ⊆ a.inner I ∧ ∀ x y,g.walk (a.inner I) x y → g.walk H x y

omit [DecidableEq D] in
theorem frames_some (I : Finset (Mask D₀)) : ∃ H,a.frames I H := by
  obtain ⟨H,hh,hf,hs⟩ := g.forestify (a.inner I)
  exact ⟨H,hf,hh,hs⟩

omit [DecidableEq D] in
theorem funded_end (I : Finset (Mask D₀)) (e : E) (v : V) :
    0 ≤ (if g.edgeEnd e v then a.clipped I e else 0) := by
  split
  · exact a.clipped_nn ..
  · exact le_rfl

omit [DecidableEq D] in
theorem money_nn (I : Finset (Mask D₀)) (H : Finset E) (x : V) :
    0 ≤ a.purse I H x := add_nonneg (mul_nonneg (by norm_num)
      (g.cash_nn ..)) (sum_nonneg fun e _ => a.funded_end I e x)

omit [DecidableEq D] in
theorem actual_floor (I : Finset (Mask D₀)) (H : Finset E) (x : V) :
    2*g.supportCash H x ≤ a.purse I H x :=
  le_add_of_nonneg_right (sum_nonneg fun e _ => a.funded_end I e x)

omit [DecidableEq D] in
theorem long_claim (hv : g.edgeEnd e₁ x) (he : e₁ ∈ F)
    (h₁ : e₁ ∉ a.inner I) (H : Finset E) :
    a.clipped I e₁ ≤ a.purse I H x := by
  apply le_trans _ (show a.pendingFunds I x ≤ a.purse I H x from
    le_add_of_nonneg_left (mul_nonneg (by norm_num) (g.cash_nn H x)))
  have hx := single_le_sum (s:=F \ a.inner I)
    (fun e _ => a.funded_end I e x) (mem_sdiff.mpr ⟨he,h₁⟩)
  rwa [ite_eq_left hv] at hx

omit [DecidableEq D] in
theorem pending_sum (I : Finset (Mask D₀)) :
    (∑ x,a.pendingFunds I x) ≤ 2*∑ e ∈ F \ a.inner I, a.clipped I e := by
  unfold pendingFunds
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (a.clipped_nn ..)
  have hsub : univ.filter (g.edgeEnd e) ⊆ {(g.ends e).1,(g.ends e).2} :=
    fun _ h => mem_insert.mpr ((mem_filter.mp h).2.imp_right mem_singleton.mpr)
  exact_mod_cast ((card_le_card hsub).trans (card_le_two ..))

omit [DecidableEq D] in
theorem bank (hf : a.frames I H) :
    (∑ v,a.purse I H v) ≤ 4*(∑ e ∈ F,a.clipped I e) := by
  have he : g.bill (a.inner I)=∑ e ∈ a.inner I,a.clipped I e :=
    sum_congr rfl fun _ h => (a.solid h).symm
  have hm := (g.bill_mono hf.2.1).trans_eq he
  have h₁ := sum_sdiff (f:=a.clipped I) (show a.inner I ⊆ F from filter_subset ..)
  have h₂ := sum_nonneg (s:=F \ a.inner I) fun e _ => a.clipped_nn I e
  unfold purse
  rw [sum_add_distrib,←mul_sum,R67.Net.cash_sum]
  linarith only [hm,h₁,h₂,a.pending_sum I]

end Frame
end
end R65.Supply.Transport