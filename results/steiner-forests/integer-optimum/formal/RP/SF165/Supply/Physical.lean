import RP.SF165.Supply.Policy
import RP.SF167.OccurrenceSum
import RP.SF165.Supply.Balance

/-! An exact rejection inequality in the original graph. The same
selected family is used for the realized prizes, the charged transports
and the available idle support. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (Occ total book word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}


variable {kind : Kind} {K : Type} {O : Finset K}

omit [DecidableEq D] [QCode D] [Fintype D] [QCode V] [Fintype V] in
theorem jobs_union (D : Type) [DecidableEq D] (O : Finset K) (f : K → Finset (V × V)) :
    jobs D (O.biUnion f) = O.biUnion (fun j => jobs D (f j)) := by
  ext t
  rw [jobs,mem_map,mem_biUnion]
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨j,hj,hu⟩ := mem_biUnion.mp h
    exact ⟨_,hj,mem_map.mpr ⟨_,hu,rfl⟩⟩
  rintro ⟨j,hj,he⟩
  obtain ⟨u,hu,rfl⟩ := mem_map.mp he
  exact ⟨_,mem_biUnion.mpr ⟨j,hj,hu⟩,rfl⟩

namespace Batch
variable (a : Batch g P F h Y T s b full H)

def unit (i : Mask D) :=
  if i ∈ a.entries ∧ a.alt i=true then reduced g P h s i else min 2 (s i)

/-- Idle support uses the real graph even on a row mentioning an
auxiliary name. Such a row can spend real idle assets, never transport. -/
def realUse (p : a.State) (I : Finset (Mask D)) :=
  ship P ((a.frame p).goods I)
def idle (p : a.State) (I : Finset (Mask D)) (U : Finset V) :=
  g.width (a.carrier \ a.realUse p I) (tag U)
def proceeds (p : a.State) (I : Finset (Mask D)) (o : Occ V E) :=
  (a.idle p I o.2 : ℚ) + (a.frame p).claimCost I o.1 o.2 / Cfg.phys

def income (p : a.State) (I : Finset (Mask D)) :=
  total (book g T) (a.proceeds p I) + ∑ i ∈ I,a.unit i*g.publicTime P h i

theorem real_sub (p : a.State) (I : Finset (Mask D)) : a.realUse p I ⊆ a.carrier := by
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
  have hx := (a.frame p).sub I (mem_toLeft.mp h₁)
  exact (mem_union.mp (inl_mem_disjSum.mp hx)).resolve_left h₂

theorem measured (p : a.State) (I : Finset (Mask D)) :
    Cfg.phys*total (book g T) (a.proceeds p I) =
      Cfg.phys*sumOver g T (fun _ U => (a.idle p I U:ℚ)) +
        sumOver g T ((a.frame p).claimCost I) := by
  rw [total.over]
  simp only [sumOver,proceeds,add_mul,mul_sum,mul_add,←mul_assoc,mul_div_cancel₀ _ phys_pos.ne',
    sum_add_distrib]

theorem exact_value (τ : ℚ) (i : Mask D) :
    a.value τ i = net (g.publicTime P h i) (a.unit i) τ := by
  unfold value unit
  split <;> rfl

theorem funding (τ : ℚ) (p : a.State) (I : Finset (Mask D)) :
    Cfg.phys*a.income p I + (a.frame p).bill (a.value τ) I ≤
      (Cfg.phys+2*Cfg.ε)*g.bill a.carrier + I.card*τ := by
  have hb := mul_le_mul_of_nonneg_left
    (residual_price a.clock a.history (a.carrier \ a.realUse p I)) phys_pos.le
  have hx := congrArg (fun v : ℚ => Cfg.phys*v) (g.bill_diff (a.real_sub p I))
  have hh := mul_le_mul_of_nonneg_left (priced g P a.carrier H)
    (by norm_num [Cfg.ε] : 0≤2*Cfg.ε)
  have h₁ : (∑ i ∈ I,(Cfg.phys*(a.unit i*g.publicTime P h i)-τ)) ≤ ∑ i ∈ I,a.value τ i := by
    refine sum_le_sum fun i _ => ?_
    rw [a.exact_value,←mul_assoc]
    exact le_max_right ..
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h₁
  rw [income,mul_add,a.measured,Frame.bill,price]
  unfold idle realUse at *
  linarith only [hb,hx,hh,h₁]

end Batch

variable [Fintype E] [Nonempty V]
  {A₀ : K → Batch g P F h Y T s (kind.view g P h b) kind.all H}

structure Group (g : Net V E D) (P F : Finset E) (h : History E)
    (Y : ℚ) (T : Finset (Era V E)) (s : Mask D → ℚ)
    (b : ListOf D) (kind : Kind) (H R : Finset D) (B : Finset (Mask D)) (O : Finset K)
    (A₀ : K → Batch g P F h Y T s (kind.view g P h b) kind.all H) : Prop where
  named : B ⊆ g.labels P h
  roots : R.card ≤ rootCap kind.base
  aux : H.card ≤ 2*rootCap kind.base
  seeds : (O.biUnion fun j => (A₀ j).base).card ≤ 2*rootCap kind.base
  form : WellFormed g kind.base R H (O.biUnion fun j => (A₀ j).base)
  measures : Reads g R (O.biUnion fun j => (A₀ j).base) B
  untouched : ∀ i ∈ B,silentOn H i
  count : O.card ≤ kind.setup.b
  distinct : (O : Set K).PairwiseDisjoint (fun j => (A₀ j).entries)
  pool : ∀ j ∈ O,∀ i ∈ (A₀ j).entries,silentOn R i
  fits : ∀ j ∈ O,(A₀ j).base.card ≤ kind.setup.n

set_option maxHeartbeats 900000 in
theorem Denied.joint (h₀ : Denied g P h s τ b kind)
    (hA : Group g P F h Y T s b kind H R B O A₀) :
    ∃ p : ∀ j,(A₀ j).State,∃ I : K → Finset (Mask D),
      (∀ j ∈ O,I j ⊆ (A₀ j).entries ∧ (A₀ j).Consistent (p j) (I j)) ∧
      (∑ i ∈ B,awards g P h s τ i) ≤
        ∑ j ∈ O, ((A₀ j).frame (p j)).bill ((A₀ j).value τ) (I j) := by
  have he := h₀ R H _ B hA.named hA.roots hA.aux hA.seeds hA.form hA.measures hA.untouched
  rw [jobs_union] at he
  have hsub (j) (hj : j ∈ O) : (A₀ j).entries ⊆ pool (kind.view g P h b) R H := by
    intro i hi
    exact mem_filter.mpr ⟨(A₀ j).eligible hi,fun d hd =>
      (mem_union.mp hd).elim (hA.pool _ hj _ hi d) ((A₀ j).quietRows _ hi d)⟩
  obtain ⟨v,hv,hw⟩ := Sale.Certified.family (r:=kind.setup) (roots:=fun j => jobs D (A₀ j).base) (rows:=fun j => (A₀ j).entries) he hA.count hA.distinct hsub
    (fun j hj => (job_size D _).le.trans (hA.fits j hj))
    (cost:=fun j => (A₀ j).receipt τ)
    (fun j _ => (A₀ j).priced_for τ kind.base)
  let : ∀ j,Nonempty (A₀ j).State := fun j => ⟨(A₀ j).start⟩
  unfold Batch.receipt at hv
  choose! p I hi hp heq using hv
  refine ⟨p,I,fun j hj => ⟨hi j hj,hp j hj⟩,hw.trans_eq ?_⟩
  exact sum_congr rfl fun j hj => (heq j hj).symm

theorem Denied.original (h₀ : Denied g P h s τ b kind)
    (hA : Group g P F h Y T s b kind H R B O A₀) :
    ∃ p : ∀ j,(A₀ j).State,∃ I : K → Finset (Mask D),
      (∀ j ∈ O,I j ⊆ (A₀ j).entries ∧ (A₀ j).Consistent (p j) (I j)) ∧
      (∑ i ∈ B,s i*g.publicTime P h i) + (∑ j ∈ O,(A₀ j).income (p j) (I j)) ≤
        (1+2*Cfg.ε/Cfg.phys)*(∑ j ∈ O,g.bill (A₀ j).carrier) +
          ((B.card:ℚ) + ∑ j ∈ O,((I j).card:ℚ))*τ/Cfg.phys := by
  obtain ⟨p,I,hp,hb⟩ := h₀.joint hA
  refine ⟨p,I,hp,?_⟩
  have hq := sum_le_sum (s:=O) fun j _ => (A₀ j).funding τ (p j) (I j)
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,←mul_sum,←sum_mul] at hq
  have ha : (∑ i ∈ B,(Cfg.phys*(s i*g.publicTime P h i)-τ)) ≤
      ∑ i ∈ B,awards g P h s τ i := by
    apply sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact le_max_right ..
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at ha
  unfold Cfg.phys at *
  linarith only [ha,hb,hq]

end
end R65.Supply.Pins
