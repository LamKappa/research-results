import RP.SF167.Market
import RP.SF167.Balances
/-! A book satisfying the pre-rounding high and low envelopes controls
two actual executions. Neither execution has a remaining-optimum input. -/
namespace R67
open Finset
open scoped Classical
noncomputable section

namespace Net
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (g : Net V E D) {P : Finset E} {h : History E}
theorem ledger_funded (hh : g.Progress P g.cost h) :
    g.Funded P (g.records h P 0).get univ := by
  let arr := g.records h P 0
  have hr (i : Fin arr.length) := g.record_active hh 0 _ (arr.get_mem i)
  refine ⟨fun i _ => (hr i).1,fun i _ => (hr i).2.1,?_⟩
  intro e
  rw [sum_get arr (fun z => g.charge z e)]
  exact g.record_cost hh g.nn 0 e
end Net

namespace Market
variable {V E D : Type} [DecidableEq E] [Fintype D] {g : Net V E D}
    {M : Market E D} {T Y : ℚ} {y w : Mask D → ℚ}

structure PublicRows (M : Market E D) (g : Net V E D) (Y T : ℚ)
    (y w : Mask D → ℚ) : Prop where
  bounds : ∀ j, 0 ≤ w j ∧ w j ≤ refundCap * y j
  balance : ∃ L : ℚ, L ≤ Y ∧
    g.bill M.stop ≤ 2*u*Y + haltWeight*T + k*L + quoteSlack*k*Y ∧
    k*L + p*M.C g - J*M.earned w ≤ 2*u*(T-Y) + compErr*T

omit [DecidableEq E] in
theorem PublicRows.price (hc : M.PublicRows g Y T y w) (hy : 0 ≤ Y) (ht : Y ≤ T) :
    g.bill M.stop + p*M.C g - J*M.earned w +
      (J/B₀*(refundCap*massCap*(quoteCap*massCap))+J*eta*(1+massCap)/2*refundCap)*Y ≤ (r-δ)*T := by
  obtain ⟨L,_,h1,h2⟩ := hc.balance
  have cap := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ quoteSlack*k+J/B₀*(refundCap*massCap*(quoteCap*massCap))+J*eta*(1+massCap)/2*refundCap by norm_num [quoteSlack,k,J,B₀,eta,refundCap,massCap,quoteCap])
  have goal := mul_le_mul_of_nonneg_right Pack.numeric (hy.trans ht)
  change (2*u+haltWeight+quoteSlack*k+compErr+J/B₀*(refundCap*massCap*(quoteCap*massCap))+J*eta*(1+massCap)/2*refundCap)*T ≤ _ at goal
  linarith only [h1,cap,goal,h2]

def billable (M : Market E D) (g : Net V E D) (y : Mask D → ℚ) (t : Slot) :=
  Bid.secure M.bid (Pack.chosen (M.packed g y) t)

/-- The receipt uses the same physical support as the recursive call. -/
theorem billable_support (M : Market E D) (g : Net V E D)
    (y : Mask D → ℚ) (t : Slot) :
    (M.billable g y t).buy = (M.batches g y).purchase t := rfl

variable {P : Finset E}
theorem billable_cert (h : M.Local g P y Y) (t : Slot) :
    Bid.certified g P (M.billable g y t) :=
  Bid.secured _ _ (fun i _ => h.cert i)

theorem PublicRows.slot (hc : M.PublicRows g Y T y w)
    (h : M.Local g P y Y) (t : Slot) {u' : ℚ}
    (hr : u' + (∑ j ∈ (M.billable g y t).claim, w j) ≤ T) :
    g.bill ((M.batches g y).purchase t) + r*u' - r*T ≤
        Pack.estimateTerms M.bid (M.prices g) (fun j => refundCap * y j) w (Pack.chosen (M.packed g y) t) := by
  let A := Pack.chosen (M.packed g y) t
  have hv : ∑ i ∈ A, Bid.debitTo M.bid w i ≤
      (∑ j ∈ (M.billable g y t).claim, w j) +
      ∑ i ∈ A, ∑ j ∈ A, Bid.collision M.bid (fun j => refundCap * y j) i j := by
    unfold billable
    rw [Bid.safe_total _ A (fun i _ => h.cert i) (fun i _ => h.names i),← sum_add_distrib]
    exact sum_le_sum fun i _ => Bid.cancellation _ _ hc.bounds i
  have hu : g.bill ((M.batches g y).purchase t) ≤ ∑ i ∈ A, M.prices g i :=
    Bid.pool_bound M.bid A g
  unfold Pack.estimateTerms
  rw [sum_sub_distrib,←mul_sum]
  unfold A at *
  linarith only [hu,mul_le_mul_of_nonneg_left hv r_pos.le,mul_le_mul_of_nonneg_left hr r_pos.le]

variable [Fintype V] [DecidableEq V] {hist : History E}

theorem PublicRows.drift (hh : g.Progress P g.cost hist)
    (hc : M.PublicRows g (g.volume hist P) T (g.publicTime P hist) w)
    (h : M.Local g P (g.publicTime P hist) (g.volume hist P))
    (ht : g.volume hist P ≤ T) (t : Slot → ℚ)
    (hr : ∀ i, t i + (∑ j ∈ (M.billable g (g.publicTime P hist) i).claim, w j) ≤ T) :
    g.bill M.stop + p * (∑ i : Slot, unit *
       (g.bill ((M.batches g (g.publicTime P hist)).purchase i) + r*t i - r*T)) ≤ (r-δ)*T := by
  let y := g.publicTime P hist
  have hc1 := Bid.all_scaled M.bid (g.ledger_funded hh) M.nn h.total h.cert
  have h0 := Pack.universal M.bid M.mass (M.prices g) (fun j => refundCap * y j) (fun i => ⟨M.nn i,h.one i⟩)
    h.total (fun j => mul_nonneg ref_pos.le (g.public_nn _ _ j)) hc1 w hc.bounds
  have hs := mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (hc.slot h i (hr i)) unit_pos.le)) p_pos.le
  have he := hs.trans h0
  have hsum : (∑ σ, refundCap * y σ) = refundCap * g.volume hist P := by
    rw [← mul_sum, show (∑ σ, y σ) = _ from g.sum_public hh]
  rw [hsum] at he
  have hg := hc.price (by linarith only [h.cap,g.bill_nn M.stop]) ht
  have ha := h.revenue_margin
  unfold C earned v at hg
  unfold C at ha
  linarith only [he,hg,ha]

variable [Fintype E] {F : Finset E}

def Requested (M : Market E D) (g : Net V E D) (y : Mask D → ℚ) (x : Bid E D) : Prop :=
  (∃ i,M.bid i=x) ∨ (∃ t,M.billable g y t=x)

/-- Subtraction is needed only for every actual order and all of the actual
packed slots. Each may resolve more rows than it charges. -/
structure Ready (M : Market E D) (g : Net V E D) (P : Finset E)
    (hist : History E) (F : Finset E) where
  w : Mask D → ℚ
  publicRow : M.PublicRows g (g.volume hist P) (g.bill F) (g.publicTime P hist) w
  subtract : ∀ b : Bid E D, Bid.certified g P b → M.Requested g (g.publicTime P hist) b →
    ∃ H ⊆ F \ (P ∪ b.buy), g.completes (P ∪ b.buy) H ∧
      g.bill H + ∑ j ∈ b.claim, w j ≤ g.bill F

theorem Local.mass_drift (hb : M.Ready g P hist F)
    (h : M.Local g P (g.publicTime P hist) Y) :
    p*(∑ i, M.mass i*(M.prices g i + r*g.opt (P ∪ (M.bid i).buy) - r*g.bill F)) ≤
       p*M.C g - J*M.earned (hb.w) := by
  let w := hb.w
  have hi (i : Fin M.count) :
      M.prices g i + r*g.opt (P ∪ (M.bid i).buy) - r*g.bill F ≤
        M.prices g i - r*Bid.debitTo M.bid w i := by
    obtain ⟨H,_,hc,hq⟩ := hb.subtract _ (h.cert i) (.inl ⟨i,rfl⟩)
    have h0 : g.opt (P ∪ (M.bid i).buy) + Bid.debitTo M.bid w i ≤ g.bill F :=
        (add_le_add_left (g.opt_le hc) _).trans hq
    linarith only [mul_le_mul_of_nonneg_left h0 r_pos.le]
  have hs := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hi i) (M.nn i)
  apply (mul_le_mul_of_nonneg_left hs p_pos.le).trans
  have he : (∑ i, M.mass i*(r*Bid.debitTo M.bid w i)) = r*M.earned w := by
    rw [show M.earned w = _ from (Bid.ledger_sum M.bid M.mass w).symm,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mul_sub,sum_sub_distrib,he]
  unfold C w
  rw [J_eq]
  exact le_of_eq (by ring)


theorem bound_for_both (hh : g.Progress P g.cost hist) (hf : g.Minimal P F)
    (hl : M.Local g P (g.publicTime P hist) (g.volume hist P))
    (hb : M.Ready g P hist F) :
    let y := g.publicTime P hist
    let T := g.bill F
    (g.bill M.stop + p * (∑ t : Slot, unit *
      (g.bill (M.combo g y t).buy + r*g.opt (P ∪ (M.combo g y t).buy) - r*T)) ≤ (r-δ)*T) ∧
    (g.bill M.stop + p * (∑ i, M.mass i *
      (g.bill (M.bid i).buy + r*g.opt (P ∪ (M.bid i).buy) - r*T)) ≤ (r-δ)*T) := by
  intro y T
  have hv : g.volume hist P ≤ T := (g.vol_cover hh g.nn
    (g.covers_true hf.serves)).trans_eq (g.value_true _)
  have hnn : 0 ≤ g.volume hist P := by
    rw [← g.sum_public hh]
    exact sum_nonneg fun _ _ => g.public_nn _ _ _
  have hg := hb.publicRow.price hnn hv
  have hp := hb.publicRow.drift hh hl hv (fun i => g.opt (P ∪ (M.combo g y i).buy)) (by
    intro i
    obtain ⟨H,_,hs,hr⟩ := hb.subtract _ (billable_cert hl i) (.inr ⟨i,rfl⟩)
    exact (add_le_add_left (g.opt_le hs) _).trans hr)
  have hs := Local.mass_drift hb hl
  have he : 0 ≤ (J/B₀*(refundCap*massCap*(quoteCap*massCap))+J*eta*(1+massCap)/2*refundCap) * g.volume hist P :=
    mul_nonneg (by norm_num [J,B₀,eta,refundCap,massCap,quoteCap]) hnn
  constructor
  · exact hp
  · exact (add_le_add_right hs _).trans (by linarith only [hg,he])

end Market

/-- A front is constructed without an F argument. It is evaluated only
on the actual purchased prefix passed by the caller. -/
abbrev Front (E D : Type) := Finset E → Market E D

namespace Front
variable {V E D : Type} [Fintype E] [DecidableEq E] [Fintype D]
    [Fintype V] [DecidableEq V]
    (a : Front E D) (g : Net V E D) (es : List E)

def deterministic : Program E where
  leaf := g.ordinaryOut es
  book P := (a P).batches g (g.publicTime P (g.ordinary es P))

def randomized : Program E where
  leaf := g.ordinaryOut es
  book P := (a P).singles

structure Valid : Prop where
  pricing : ∀ P, (a P).Local g P (g.publicTime P (g.ordinary es P)) (g.ordinaryY es P)
  compare : ∀ P F, g.Minimal P F → Nonempty ((a P).Ready g P (g.ordinary es P) F)


theorem well (hg : g.possible) (hall : ∀ i, i ∈ es) (h : Valid a g es) :
    (deterministic a g es).wellFormed g :=
  ⟨fun P => (g.ordinary_two hg es hall P).1,fun P => (h.pricing P).stop⟩

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem slot_total (M : Market E D) (y : Mask D → ℚ) : (M.batches g y).total = B₀ := by
  change (∑ _ : Slot, unit) = _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,size_eq]

theorem actual_lift (hg : g.possible) (hall : ∀ i, i ∈ es) (h : Valid a g es)
    (n : ℕ) (P : Finset E) :
    (deterministic a g es).admits g n P (g.opt P) := by
  induction n generalizing P with
  | zero =>
    exact ⟨g.opt_nonneg _,(g.ordinary_two hg es hall P).2⟩
  | succ n ih =>
    obtain ⟨F,hf,he⟩ := g.optimal_minimal hg P
    have hb := (Market.bound_for_both (g.ordinary_spec hg es hall P) hf
      (h.pricing P) (h.compare _ _ hf).some).1
    rw [he] at hb
    let A := deterministic a g es
    let y := g.publicTime P (g.ordinary es P)
    rw [Program.admits]
    refine ⟨g.opt_nonneg _,fun i => g.opt (A.nextSet P i),?_,hb,?_⟩
    · exact (slot_total g (a P) y).le
    · intro i
      exact ⟨g.opt_anti _ _,ih _⟩

theorem compressed (hall : ∀ i, i ∈ es) (h : g.possible → Valid a g es) :
    g.returned ((deterministic a g es).solvesWith g es) (33567/20000) := by
  apply g.finish_spec es hall
  intro hg
  have hw := well a g es hg hall (h hg)
  exact ⟨Program.completes _ _ hw _ _,Program.cost_at_depth _ _
    (actual_lift a g es hg hall (h hg) _ _)⟩

theorem one_path (hg : g.possible) (hall : ∀ i, i ∈ es) (h : Valid a g es) :
    (randomized a g es).RandomChecked g := by
  refine ⟨fun P => (h.pricing P).stop,?_,fun P => (h.pricing P).one,?_,?_⟩
  · intro P
    exact (h.pricing P).cap.trans (mul_le_mul_of_nonneg_left (g.y_lower hg es hall P) (by norm_num))
  · intro P i
    exact Market.Local.strict (g.ledger_funded (g.ordinary_spec hg es hall P)) (h.pricing P) i
  · intro P
    obtain ⟨F,hf,he⟩ := g.optimal_minimal hg P
    have hb := (Market.bound_for_both (g.ordinary_spec hg es hall P) hf
      (h.pricing P) (h.compare _ _ hf).some).2
    rw [he] at hb
    exact hb

theorem random_delivery (hg : g.possible) (hall : ∀ i, i ∈ es) (h : Valid a g es) :
    let z := (randomized a g es).totalRandom g es
    z.always (fun x => ∃ H, x = some H ∧ g.serves H ∧ g.forest H) ∧
    z.mean (fun x => g.bill (x.getD ∅)) ≤ (33567/20000)*g.opt ∅ :=
  Program.random_result _ _ (one_path a g es hg hall h) hg es hall

end Front
end
end R67
