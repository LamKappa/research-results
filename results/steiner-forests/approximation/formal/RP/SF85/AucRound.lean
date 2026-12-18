import RP.SF85.AucOffers
namespace Rates.Desk
open Finset
variable {I X : Type} [DecidableEq I]
    {m : Desk I} {g : Rule I X} {w v : I → ℚ} {B : ℚ} {allowed : Trade I X → Prop}
    {st : Track I X} {r : Trade I X}

theorem safe_lower (hs : Safe m w B allowed st) (hu : m.Used st.current r)
    (hd : m.Remote r) (hr : allowed r) :
    Safe m w B allowed ⟨st.seen,m.lower st.current r,r::st.bought⟩ := by
  refine ⟨m.lower_ok hs.valid hu,?_,?_,?_,?_,?_⟩
  · simp only [List.mem_cons]
    rintro q (rfl|h)
    · exact hr
    · exact hs.authorized _ h
  · intro i hi
    have ht := hs.met i hi
    simp only [asked,List.map_cons,List.sum_cons,lower] at ht ⊢
    split <;> linarith only [ht]
  · have lt := hs.surplus
    simp only [totalCost,totalRefund,List.map_cons,List.sum_cons] at lt ⊢
    linarith only [lt,m.lowering hu hd w]
  · have hh := mul_le_mul_of_nonneg_left (m.income_bound hs.valid hu) m.step_pos.le
    have ht := hs.cap
    simp only [totalCost,List.map_cons,List.sum_cons,lower_sum r st.current m.y hu.1] at ht ⊢
    linarith only [ht,hh]
  · have hm := lower_sum r st.current (fun _ => 1) hu.1
    simp only [mul_one,sum_const,nsmul_eq_mul] at hm
    have h₀ : (1 : ℚ) ≤ r.names.card := by exact_mod_cast card_pos.mpr hu.2.1
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hs.timer,hm, mul_le_mul_of_nonneg_left h₀ m.step_pos.le]

theorem safe_act (hs : Safe m w B allowed st) (hc : m.Correct g w B allowed) :
    Safe m w B allowed (m.act g st) := by
  unfold act
  cases h : g st.current with
  | increase v =>
    obtain ⟨hv,hr⟩ := hc.reject _ hs.valid v h
    exact safe_grow hs hv hc.refund hr
  | decrease b =>
    obtain ⟨hu,hd,ha⟩ := hc.real _ hs.valid b h
    exact safe_lower hs hu hd ha

theorem advance (hc : m.Correct g w B allowed) (n : ℕ) :
    let st := m.run g n
    m.Safe w B allowed st ∧ st.seen ≤ m.rounds ∧
      (st.seen=m.rounds ∨ st.seen+st.bought.length=n) := by
  induction n with
  | zero =>
    exact ⟨safe_start hc,Nat.zero_le _,Or.inr rfl⟩
  | succ n ih =>
    obtain ⟨hs,ht,hl⟩ := ih
    rw [run]
    dsimp only
    split
    · next hp =>
      have h₁ := hl.resolve_left (ne_of_lt hp)
      refine ⟨safe_act hs hc,?_⟩
      unfold act
      cases g (m.run g n).current <;> simp only [List.length_cons] <;> omega
    · next hn => exact ⟨hs,ht,Or.inl (by omega)⟩

theorem shorter (hs : Safe m w B allowed st) :
    st.bought.length ≤ st.seen*m.size := by
  have h := sum_nonneg (s:=m.keys) fun i hi => (hs.valid i hi).1
  have he : (st.bought.length:ℚ) ≤ ((st.seen*m.size:ℕ):ℚ) := by
    apply le_of_mul_le_mul_left _ m.step_pos
    rw [Nat.cast_mul]
    linarith only [hs.timer,h]
  exact_mod_cast he

private theorem finished {n s u b : ℕ}
    (h : u ≤ s*n) (hl : s ≤ b) (hc : s=b ∨ s+u=(n+1)*b) : s=b := by
  rcases hc with h₀|he
  · exact h₀
  have hh : (n+1)*b ≤ (n+1)*s := by
    rw [add_mul n 1 s, one_mul,mul_comm n s]
    exact he.ge.trans ((Nat.add_le_add_left h s).trans_eq (Nat.add_comm ..))
  exact hl.antisymm (Nat.le_of_mul_le_mul_left hh (Nat.zero_lt_succ n))

theorem finish_run (hc : m.Correct g w B allowed) :
    let st := m.run g m.fuel
    m.Safe w B allowed st ∧ st.seen=m.rounds := by
  obtain ⟨hs,ht,hl⟩ := advance hc m.fuel
  exact ⟨hs,finished (shorter hs) ht hl⟩

theorem count_bound (hc : m.Correct g w B allowed) :
    (m.sales g).length ≤ m.rounds*m.size := by
  obtain ⟨hs,he⟩ := finish_run hc
  have h := shorter hs
  rw [he] at h
  exact h

end Rates.Desk
