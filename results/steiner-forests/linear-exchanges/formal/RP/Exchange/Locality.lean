import RP.Exchange.Collapse
/-! Strict net increase from any nonempty small set of new spokes.
A degree-one hub still costs the full price of its edge. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section

theorem count_bill {m h k y l r w : ℕ} (hs : 2*k ≤ h)
    (hr : (10*m)*r ≤ h) (hy : y+k ≤ h+r)
    (hl : y ≤ l+k+k/(4*m)) (hw : w + m*l ≤ 2*m*y + k) :
    4*w + h ≤ 4*(h*(m+1)) := by
  have ha := Nat.mul_le_mul_left m hy
  have hb := Nat.mul_le_mul_left m hl
  have hc := Nat.mul_div_le k (4*m)
  nlinarith only [hs,hr,ha,hb,hc,hw]

variable {d b n : ℕ} (m : ℕ) (R : Finset (Old d b n)) (A : Finset (Leaf d b n))

theorem pieces_sub (i : Arm d b) : pieces R A i ⊆ pieces R univ i :=
  erase_subset_erase _ (image_mono _ (filter_subset_filter _ (subset_univ _)))

theorem tag_bound : (tags R A).card ≤ A.card :=
  (card_le_card (erase_subset ..)).trans card_image_le

theorem add_surcharges (hm : 4 ≤ m) :
    ∑ i, refund m R i + m*(paidArms R A).card ≤
      2*m*(tags R univ).card + ∑ i, spike R i := by
  rw [← sum_pieces, mul_comm m, ← indicator',mul_sum,← sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hc : 0 < count R i
  · have h := arm_margin m R i hm hc
    unfold load at h
    split <;> omega
  rw [no_deletion m R i (by omega) hm]
  split
  next hh =>
    have hp := (mem_filter.mp hh).2.trans_le (card_le_card (pieces_sub R A i))
    exact (zero_add _).trans_le ((le_trans (by omega : m ≤ 2*m)
      (Nat.le_mul_of_pos_right _ hp)).trans (Nat.le_add_right _ _))
  next => simp

theorem mark_leaf {x y : Leaf d b n} (h : mark R y = some (leafId x)) : y = x := by
  unfold mark at h
  split at h
  next =>
    have hh := Option.some.inj h
    exact Prod.ext (congrArg (fun e : Old d b n => e.1) hh)
      (Sum.inr.inj (congrArg (fun e : Old d b n => e.2) hh))
  next =>
    rcases stemTag_local R y.1 ((atPos y.2).val+1) with he|⟨p,he,_⟩
    · simp [he] at h
    simp [he,leafId,sp] at h

namespace Diagram
variable (g : Diagram d b n)

theorem disconnected_paid (hd : 2 ≤ d) (hf : Required g R A) {x : Leaf d b n}
    (ht : leafId x ∈ R) : x ∈ g.active A := by
  have he : mark R x = some (leafId x) := ite_eq_left ht
  have hh : mark R x ∈ tags R univ :=
    mem_erase.mpr ⟨by rw [he]; simp,mem_image_of_mem _ (mem_univ x)⟩
  rw [g.no_marooned R A hd hf] at hh
  obtain ⟨y,hy,heq⟩ := mem_image.mp (mem_erase.mp hh).2
  exact mark_leaf R (heq.trans he) ▸ hy

def specials (A : Finset (Leaf d b n)) :=
  A.filter fun x => ∃ u : Bool, x.2 = .inr u

theorem special_hubs :
    (specials A).card ≤ (g.hubs A).card := by
  apply card_le_card_of_injOn g.supplier
  · intro x hx
    exact mem_image_of_mem _ (mem_filter.mp hx).1
  · rintro ⟨i,t⟩ hi ⟨j,u⟩ hj he
    obtain ⟨a,ha⟩ := (mem_filter.mp hi).2
    obtain ⟨c,hc⟩ := (mem_filter.mp hj).2
    change t = .inr a at ha
    change u = .inr c at hc
    subst t u
    have hrail := congrArg (fun G : Hub d b => G.1.1) he
    simp only [supplier,g.last,hubOf] at hrail
    have h₁ := g.located (i,.inr a)
    have h₂ := g.located (j,.inr c)
    simp only at h₁ h₂
    rw [hrail,he] at h₁
    exact h₁.symm.trans h₂

theorem sum_spike (hd : 2 ≤ d) (hf : Required g R A) :
    (∑ i, spike R i) ≤ (g.hubs (g.active A)).card := by
  let P := specials (g.active A)
  have hu : ∀ i, spike R i ≤ (localLeaves P i).card := by
    intro i
    unfold spike
    split
    next h =>
      have hp : 0 < (removedSpecial R i).card := h.2.symm ▸ Nat.zero_lt_one
      obtain ⟨u,hu⟩ := card_pos.mp hp
      have ha := g.disconnected_paid R A hd hf (x:=(i,.inr u)) (mem_filter.mp hu).2
      exact card_pos.mpr ⟨(i,.inr u),mem_filter.mpr ⟨mem_filter.mpr ⟨ha,u,rfl⟩,rfl⟩⟩
    next => exact Nat.zero_le _
  exact (sum_le_sum (s:=univ) fun i _ => hu i).trans ((sum_local P).trans_le
    (g.special_hubs (g.active A)))

theorem local_bound {s : ℕ} (hm : 4 ≤ m) (hd : d = 10*m) (hx : Expands g.π m s)
    (hf : Required g R A) (hs : (g.hubs A).card ≤ s) :
    4*before m d b n + A.card ≤ 4*fee m R A := by
  have hd' : 2 ≤ d := by omega
  let S := g.active A
  obtain ⟨f,hc,hf'⟩ := g.collapse R S
  have hr := g.class_edges R A hd' hf f hc
  conv at hr => lhs; lhs; rw [hd]
  have hh := (card_le_card (g.hubs_active A)).trans hs
  have hu := g.repetitions S hx hh
  have ha := missing_arms R S
  have hpt : (tags R S).card ≤ (paidArms R S).card+(g.hubs S).card+(g.hubs S).card/(4*m) := by
    omega
  have hw := (add_surcharges m R S hm).trans (Nat.add_le_add_left (g.sum_spike R A hd' hf) _)
  rw [g.no_marooned R A hd' hf] at hw
  have he := count_bill (g.multiple A) hr hf' hpt hw
  have hu' := Nat.mul_le_mul_right m (card_le_card (g.active_sub A))
  nlinarith only [he,hu',card_le_card (g.active_sub A),charges m R A hm]

end Diagram
end
end Exchange
