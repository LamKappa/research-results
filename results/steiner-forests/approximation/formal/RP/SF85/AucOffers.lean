import RP.SF85.AucDecrease

namespace Rates
open Finset
variable {I X : Type}

inductive Action (I X : Type) where
 | increase : (I → ℚ) → Action I X
 | decrease : Trade I X → Action I X

structure Track (I X : Type) where
  seen : ℕ
  current : I → ℚ
  bought : List (Trade I X)

def empty (I X : Type) : Track I X := ⟨0,fun _ => 0,[]⟩

abbrev Rule (I X : Type) := (I → ℚ) → Action I X

def totalCost (xs : List (Trade I X)) := (xs.map Trade.cost).sum
def totalRefund (w : I → ℚ) (xs : List (Trade I X)) :=
  (xs.map (Desk.share w)).sum

namespace Desk
variable [DecidableEq I] (m : Desk I) (g : Rule I X)

def act (st : Track I X) : Track I X :=
  match g st.current with
  | .increase v => ⟨st.seen+1,m.grow st.current v,st.bought⟩
  | .decrease r => ⟨st.seen,m.lower st.current r,r::st.bought⟩

def run : ℕ → Track I X
 | 0 => empty I X
 | n+1 =>
    let st := run n
    if st.seen < m.rounds then m.act g st else st

def sales := (m.run g m.fuel).bought

def asked (i : I) (xs : List (Trade I X)) : ℚ :=
  (xs.map fun t => if i ∈ t.names then (1:ℚ) else 0).sum

structure Correct (w : I → ℚ) (B : ℚ) (allowed : Trade I X → Prop) : Prop where
  real : ∀ s, pricesOK m s → ∀ r, g s = .decrease r →
    m.Used s r ∧ m.Remote r ∧ allowed r
  refund : m.tight w
  reject : ∀ s, pricesOK m s → ∀ v, g s = .increase v →
    m.ReplyBound s v w B ∧ (∀ i ∈ m.keys, m.far i = true → v i = ε)

structure Safe (w : I → ℚ) (B : ℚ) (allowed : Trade I X → Prop)
    (st : Track I X) : Prop where
  valid : pricesOK m st.current
  authorized : ∀ r ∈ st.bought, allowed r
  met : ∀ i ∈ m.keys,
    st.current i + m.step*asked i st.bought ≤ m.step*st.seen
  surplus : m.pot st.current w +
    2*m.step*((1-ε)*p*totalCost st.bought - J*totalRefund w st.bought)
    ≤ (1+2/ε)*m.Y + (st.seen:ℚ)*(2*m.step*(B+2*ε*m.Y))
  cap : m.step*p*totalCost st.bought+J*(∑ i ∈ m.keys, st.current i*m.y i) ≤
      (st.seen:ℚ)*m.step*J*m.Y
  timer : m.step*st.bought.length + ∑ i ∈ m.keys, st.current i ≤
      (st.seen:ℚ)*m.size*m.step

variable {m g} {w v : I → ℚ} {B : ℚ} {allowed : Trade I X → Prop}
    {st : Track I X} {r : Trade I X}
theorem safe_start (hc : Correct m g w B allowed) : Safe m w B allowed (empty I X) := by
  refine ⟨fun _ _ => ⟨le_rfl,Jpos.le⟩,?_,?_,?_,?_,?_⟩
  · simp [empty]
  · simp [empty,asked]
  · simpa [empty,totalCost,totalRefund] using m.start hc.refund
  · simp [empty,totalCost]
  · simp [empty]

theorem safe_grow (hs : Safe m w B allowed st) (hv : m.ReplyBound st.current v w B)
    (hw : m.tight w) (hd : ∀ i ∈ m.keys, m.far i = true → v i = ε) :
    Safe m w B allowed ⟨st.seen+1,m.grow st.current v,st.bought⟩ := by
  refine ⟨m.grow_ok hs.valid hv.1,hs.authorized,?_,?_,?_,?_⟩
  · intro i hi
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [m.grow_step st.current hv.1 hi,hs.met i hi]
  · simp only [Nat.cast_add,Nat.cast_one]
    linarith only [hs.surplus,m.grow_total hs.valid hv hw hd]
  · have h := sum_le_sum (s:=m.keys) (fun i hi =>
      mul_le_mul_of_nonneg_right (m.grow_step st.current hv.1 hi) (m.positive i hi).le)
    simp only [add_mul,sum_add_distrib,←mul_sum] at h
    change (∑ i ∈ m.keys, m.grow st.current v i*m.y i) ≤
      (∑ i ∈ m.keys,st.current i*m.y i)+m.step*m.Y at h
    simp only [Nat.cast_add,Nat.cast_one]
    linarith only [hs.cap,mul_le_mul_of_nonneg_left h Jpos.le]
  · have h := sum_le_sum (s:=m.keys) (fun _ hi => m.grow_step st.current hv.1 hi)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    simp only [Nat.cast_add,Nat.cast_one]
    have ht := hs.timer
    unfold size at ht ⊢
    linarith only [ht,h]

theorem lower_sum (r : Trade I X) (s c : I → ℚ) (hr : r.names ⊆ m.keys) :
    (∑ i ∈ m.keys, m.lower s r i*c i) =
      (∑ i ∈ m.keys, s i*c i)-m.step*(∑ i ∈ r.names, c i) := by
  have h : r.names=m.keys.filter (· ∈ r.names) := by ext; simp; exact fun hr' => hr hr'
  rw [show m.step*(∑ i ∈ r.names, c i)=
      ∑ i ∈ m.keys, m.step*(if i ∈ r.names then c i else 0) by
       rw [←mul_sum,←sum_filter,←h]]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold lower
  split <;> ring

end Desk
end Rates
