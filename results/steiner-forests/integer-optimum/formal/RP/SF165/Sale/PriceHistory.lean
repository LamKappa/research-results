import RP.SF165.Sale.PriceSale
/-! Fuel-bounded deterministic auction. Any tie-breaking satisfying the
published observable tests can be used. The history is independent of w. -/
/- Adapted for C21 from RP/SF167/PriceHistory.lean, SHA-256 7f8260b4c51767706dc05cce78df9385ae294398564fc4632ecc280fe66a9d6f. -/
namespace R65.Sale
open Finset
noncomputable section

structure Server (I X : Type) where
  test : (I → ℚ) → Option (Trade I X)
  level : (I → ℚ) → (I → ℚ)

variable {I X : Type}
structure Track (I X : Type) where
  seen : ℕ
  current : I → ℚ
  bought : List (Trade I X)

def empty (I X : Type) : Track I X := ⟨0,fun _ => 0,[]⟩
def totalCost (xs : List (Trade I X)) := (xs.map R67.Auction.Trade.cost).sum
def totalRefund (w : I → ℚ) (xs : List (Trade I X)) :=
  (xs.map (share w)).sum

namespace Desk
variable [DecidableEq I] (m : Desk I) (g : Server I X)
def act (st : Track I X) : Track I X :=
  match g.test (m.shown st.current) with
  | none => ⟨st.seen+1,m.grow st.current (truncate ∘ (g.level (m.shown st.current))),st.bought⟩
  | some t => ⟨st.seen,m.drop st.current t,t::st.bought⟩

def run : ℕ → Track I X
 | 0 => empty I X
 | n+1 =>
    let st := run n
    if st.seen < m.rounds then m.act g st else st

def sales := (m.run g m.fuel).bought
def asked (i : I) (xs : List (Trade I X)) : ℚ :=
  (xs.map fun t => if i ∈ t.names then (1:ℚ) else 0).sum

structure Correct (w : I → ℚ) (B : ℚ) (allowed : Trade I X → Prop) : Prop where
  success : ∀ s, pricesOK m s → ∀ t, g.test (m.shown s) = some t →
    m.used s t ∧ allowed t
  refund : m.tight w
  reject : ∀ s, pricesOK m s → g.test (m.shown s) = none →
    m.ideal s (g.level (m.shown s)) w B

structure Safe (w : I → ℚ) (B : ℚ) (allowed : Trade I X → Prop)
    (st : Track I X) : Prop where
  valid : pricesOK m st.current
  authorized : ∀ r ∈ st.bought, allowed r
  met : ∀ i ∈ m.keys, st.current i + m.step*asked i st.bought ≤ m.step*st.seen*massCap
  surplus : p*m.pot st.current w +
    2*m.step*(p*totalCost st.bought - J*totalRefund w st.bought)
    ≤ (st.seen:ℚ)*m.growCharge B + st.bought.length*m.saleCharge
  cap : m.step*totalCost st.bought + quoteCap*(∑ i ∈ m.keys, st.current i*m.y i) ≤
      (st.seen:ℚ)*m.step*quoteCap*massCap*m.Y
  timer : m.step*st.bought.length + ∑ i ∈ m.keys, st.current i ≤
      (st.seen:ℚ)*m.size*m.step*massCap

variable {m g} {w v : I → ℚ} {B : ℚ} {allowed : Trade I X → Prop}
    {st : Track I X} {t : Trade I X}

theorem safe_start (m : Desk I) (w : I → ℚ) (B : ℚ) (allowed : Trade I X → Prop) :
    m.Safe w B allowed (empty I X) := by
  refine ⟨fun _ _ => ⟨le_rfl,posH.le⟩,?_,?_,?_,?_,?_⟩
  · simp [empty]
  · simp [empty,asked]
  · simp [empty,totalCost,totalRefund,start]
  · simp [empty,totalCost]
  · simp [empty]

theorem safe_grow (hs : m.Safe w B allowed st) (hv : m.reply st.current v w B)
    (hw : m.tight w) :
    m.Safe w B allowed ⟨st.seen+1,m.grow st.current v,st.bought⟩ := by
  refine ⟨m.grow_ok hs.valid hv.1,hs.authorized,?_,?_,?_,?_⟩
  · intro i hi
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [m.speed st.current hv.1 hi,hs.met i hi]
  · simp only [Nat.cast_add,Nat.cast_one]
    linarith only [hs.surplus,m.raise_total hw hv]
  · have h := sum_le_sum (s:=m.keys) (fun i hi =>
      mul_le_mul_of_nonneg_right (m.speed st.current hv.1 hi) (m.positive i hi).le)
    simp only [add_mul,sum_add_distrib,←mul_sum] at h
    change (∑ i ∈ m.keys, m.grow st.current v i*m.y i) ≤
      (∑ i ∈ m.keys,st.current i*m.y i)+m.step*massCap*m.Y at h
    simp only [Nat.cast_add,Nat.cast_one]
    linarith only [hs.cap,mul_le_mul_of_nonneg_left h posQ.le]
  · have h := sum_le_sum (s:=m.keys) (fun _ hi => m.speed st.current hv.1 hi)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    simp only [Nat.cast_add,Nat.cast_one]
    have ht := hs.timer
    unfold size at ht ⊢
    linarith only [ht,h]

theorem safe_drop (hs : m.Safe w B allowed st) (hu : m.used st.current t)
    (hr : allowed t) :
    m.Safe w B allowed ⟨st.seen,m.drop st.current t,t::st.bought⟩ := by
  refine ⟨m.drop_valid hs.valid hu,?_,?_,?_,?_,?_⟩
  · simp only [List.mem_cons]
    rintro q (rfl|h)
    · exact hr
    · exact hs.authorized _ h
  · intro i hi
    have ht := hs.met i hi
    simp only [asked,List.map_cons,List.sum_cons,drop] at ht ⊢
    split <;> linarith only [ht]
  · have ht := hs.surplus
    simp only [totalCost,totalRefund,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one] at ht ⊢
    linarith only [ht,m.drop_total hu w]
  · have hh := mul_le_mul_of_nonneg_left (m.cap_income hu) m.step_pos.le
    have ht := hs.cap
    simp only [totalCost,List.map_cons,List.sum_cons,m.drop_sum t st.current m.y hu.1] at ht ⊢
    linarith only [ht,hh]
  · have hm := m.drop_sum t st.current (fun _ => 1) hu.1
    simp only [mul_one,sum_const,nsmul_eq_mul] at hm
    have h₀ : (1 : ℚ) ≤ t.names.card := by exact_mod_cast card_pos.mpr hu.2.1
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hs.timer,hm,mul_le_mul_of_nonneg_left h₀ m.step_pos.le]

theorem safe_act (hs : m.Safe w B allowed st) (hc : m.Correct g w B allowed) :
    m.Safe w B allowed (m.act g st) := by
  unfold act
  cases h : g.test (m.shown st.current) with
  | none => exact safe_grow hs (m.truncate_reply hs.valid hc.refund (hc.reject _ hs.valid h)) hc.refund
  | some t => exact safe_drop hs (hc.success _ hs.valid t h).1 (hc.success _ hs.valid t h).2

theorem advance (hc : m.Correct g w B allowed) (n : ℕ) :
    let st := m.run g n
    m.Safe w B allowed st ∧ st.seen ≤ m.rounds ∧
      (st.seen=m.rounds ∨ st.seen+st.bought.length=n) := by
  induction n with
  | zero =>
    exact ⟨safe_start ..,Nat.zero_le _,Or.inr rfl⟩
  | succ n ih =>
    obtain ⟨hs,ht,hl⟩ := ih
    rw [run]
    dsimp only
    split
    · next hp =>
      have h₁ := hl.resolve_left (ne_of_lt hp)
      refine ⟨safe_act hs hc,?_⟩
      unfold act
      cases g.test (m.shown (m.run g n).current) <;> simp only [List.length_cons] <;> omega
    · next hn => exact ⟨hs,ht,Or.inl (by omega)⟩

theorem spent_le (hs : m.Safe w B allowed st) :
    (st.bought.length:ℚ) ≤ st.seen*m.size*massCap := by
  have h := sum_nonneg (s:=m.keys) fun i hi => (hs.valid i hi).1
  apply le_of_mul_le_mul_left _ m.step_pos
  linarith only [hs.timer,h]

theorem shorter (hs : m.Safe w B allowed st) :
    st.bought.length ≤ st.seen*(2*m.size) := by
  have he : (st.bought.length:ℚ) ≤ ((st.seen*(2*m.size):ℕ):ℚ) := by
    push_cast
    linarith only [spent_le hs,mul_le_mul_of_nonneg_left cap₂
      (show (0:ℚ) ≤ st.seen*(m.size:ℚ) by positivity)]
  exact_mod_cast he

theorem finish_run (hc : m.Correct g w B allowed) :
    let st := m.run g m.fuel
    m.Safe w B allowed st ∧ st.seen=m.rounds := by
  obtain ⟨hs,ht,hl⟩ := advance hc m.fuel
  refine ⟨hs,ht.antisymm ?_⟩
  rcases hl with he|he
  · exact he.ge
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ (2*m.size))
  conv => lhs; rw [← fuel,← he]
  rw [Nat.succ_eq_add_one]
  have hh := shorter hs
  nlinarith only [hh]
end Desk
end
end R65.Sale
