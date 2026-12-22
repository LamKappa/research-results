import RP.SF167.Deterministic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Exact dyadic counts. A coupon is an actual index in [0,2^b).
Skipped fractions are assigned to the stop outcome, including the empty menu. -/
namespace R67
open Finset
noncomputable section
def need (m : ℕ) := ⌈4000000 * (m : ℚ) * (1 + p*m)⌉₊
theorem need_mono {i j : ℕ} (h : i ≤ j) : need i ≤ need j := by
  have hj : (i : ℚ) ≤ (j : ℚ) := by exact_mod_cast h
  apply Nat.ceil_mono
  exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num))
    (add_le_add_right (mul_le_mul_of_nonneg_left hj p_pos.le) _)
    (by unfold p; positivity) (by positivity)
theorem enough (m : ℕ) : ∃ b : ℕ, need m ≤ 2^b :=
  ⟨need m,(Nat.lt_pow_self (n:=need m) (a:=2) (by decide)).le⟩
def widthOf (q : ℕ) := if q≤1 then 0 else (q-1).log2 + 1

theorem width_iff (k q : ℕ) : widthOf q ≤ k ↔ q ≤ 2^k := by
  unfold widthOf
  by_cases hq : q ≤ 1
  · rw [ite_eq_left hq]
    exact iff_of_true (Nat.zero_le _) (hq.trans (Nat.one_le_pow k 2 (by decide)))
  rw [ite_eq_right hq,← Nat.lt_iff_add_one_le,Nat.log2_lt (by omega)]
  omega

def bits (m : ℕ) := widthOf (need m)
theorem bits_eq (m : ℕ) : bits m = Nat.find (enough m) :=
  le_antisymm ((width_iff _ _).mpr (Nat.find_spec (enough m)))
    (Nat.find_min' (enough m) ((width_iff _ _).mp le_rfl))

theorem bits_minimal (m : ℕ) : need m ≤ 2^bits m ∧
    ∀ j < bits m, 2^j < need m :=
  by rw [bits_eq];exact ⟨Nat.find_spec (enough m),fun _ h => lt_of_not_ge (Nat.find_min (enough m) h)⟩
theorem bits_polynomial (m : ℕ) : bits m ≤ need m :=
  by rw [bits_eq];exact Nat.find_min' (enough m) (Nat.lt_pow_self (by decide)).le
theorem tickets_polynomial (m : ℕ) : 2^bits m ≤ 1+2*need m := by
  cases h : bits m with
  | zero => simp
  | succ n =>
    have h1 := (bits_minimal m).2 n (by omega)
    rw [pow_succ]
    omega

private theorem sum_expand {I α : Type} (l : List I) (c : I → ℕ) (g : I → α) (f : α → ℚ) :
    ((l.flatMap fun i => List.replicate (c i) (g i)).map f).sum =
      (l.map fun i => (c i : ℚ) * f (g i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
        ih,List.map_cons,List.sum_cons,nsmul_eq_mul]

private theorem get_sum {α : Type} (l : List α) (f : α → ℚ) (n : ℕ) (h : n=l.length) :
    (∑ i : Fin n, f (l.get (i.cast h))) = (l.map f).sum := by
  subst n
  have hs := List.sum_ofFn (f:=fun i => f (l.get i))
  change (∑ i : Fin l.length, f (l.get i)) = _
  rw [← hs]
  have hm := List.map_ofFn (f:=l.get) (g:=f)
  rw [List.ofFn_get] at hm
  exact congrArg List.sum hm.symm

/-- At most b comparisons. No integer part of a rational is read. -/
def locate : ℕ → ℚ → ℕ
  | 0,_ => 0
  | b+1,q =>
    let t := 2 * locate b (q/2)
    if (t:ℚ)+1 ≤ q then t+1 else t

theorem locate_spec (b : ℕ) (q : ℚ) (h : 0 ≤ q) (h' : q < 2^b) :
    (locate b q : ℚ) ≤ q ∧ q < (locate b q : ℚ)+1 := by
  induction b generalizing q with
  | zero => simp only [locate,Nat.cast_zero,zero_add];exact ⟨h,by simpa using h'⟩
  | succ b ih =>
    rw [pow_succ] at h'
    obtain ⟨hl,hu⟩ := ih (q/2) (by linarith) (by linarith)
    rw [locate]
    split <;> push_cast at * <;> constructor <;> linarith

/-- Select an interval without storing the repetitions. The tail is the stop outcome. -/
def interval {I : Type} (c : I → ℕ) : List I → ℕ → Option I
  | [],_ => none
  | i::l,j => if j < c i then some i else interval c l (j-c i)

theorem interval_spec {I : Type} (c : I → ℕ) (l : List I) (j : ℕ) :
    interval c l j = ((l.flatMap fun i => List.replicate (c i) (some i))[j]?).getD none := by
  induction l generalizing j with
  | nil => simp [interval]
  | cons i l ih =>
    rw [interval,List.flatMap_cons]
    split
    · next h =>
      rw [List.getElem?_append_left (by simpa using h),List.getElem?_replicate,ite_eq_left h]
      rfl
    · next h =>
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h),List.length_replicate,ih]

namespace Menu
variable {E : Type} (a : Menu E)
def total : ℚ := ∑ i, a.mass i
def norm : ℚ := 1 + p*a.total
def size := 2^bits a.count
def exactTickets (i : Fin a.count) : ℚ := a.size * p * a.mass i / a.norm
theorem size_pos : 0 < a.size := by unfold size; positivity
theorem norm_pos : 0 < a.norm := by
  have ht : 0 ≤ a.total := sum_nonneg fun i _ => a.nn i
  unfold norm
  have hp := p_pos
  positivity

theorem ticket_nn (i : Fin a.count) : 0 ≤ a.exactTickets i := by
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p_pos.le)
    (a.nn i)) a.norm_pos.le

theorem ticket_lt (i : Fin a.count) : a.exactTickets i < 2 ^ bits a.count := by
  have hi : a.mass i ≤ a.total := single_le_sum (fun i _ => a.nn i) (mem_univ i)
  have h : p*a.mass i < a.norm :=
    (mul_le_mul_of_nonneg_left hi p_pos.le).trans_lt (lt_add_of_pos_left _ (by norm_num : (0:ℚ)<1))
  have h' := mul_lt_mul_of_pos_left h (show 0 < (a.size : ℚ) by exact_mod_cast a.size_pos)
  have eq : 2 ^ bits a.count = (a.size:ℚ) := by simp [size]
  rw [eq,exactTickets,div_lt_iff₀ a.norm_pos,mul_assoc]
  exact h'

def tickets (i : Fin a.count) : ℕ := locate (bits a.count) (a.exactTickets i)
def used : ℕ := ∑ i, a.tickets i

theorem rounds (i : Fin a.count) : (a.tickets i : ℚ) ≤ a.exactTickets i ∧
    a.exactTickets i < (a.tickets i : ℚ)+1 :=
  locate_spec _ _ (a.ticket_nn i) (a.ticket_lt i)

theorem round_le (i : Fin a.count) : (a.tickets i : ℚ)*a.norm ≤ a.size*p*a.mass i :=
  (le_div_iff₀ a.norm_pos).mp (a.rounds i).1

theorem round_gt (i : Fin a.count) :
    a.size*p*a.mass i < ((a.tickets i : ℚ)+1)*a.norm :=
  (div_lt_iff₀ a.norm_pos).mp (a.rounds i).2

theorem used_le : a.used ≤ a.size := by
  have h1 := sum_le_sum (s:=univ) fun i _ => a.round_le i
  rw [← sum_mul,← mul_sum,← Nat.cast_sum] at h1
  have h2 : (a.used : ℚ)*a.norm ≤ (a.size : ℚ)*a.norm := by
    unfold used norm total
    unfold norm total at h1
    linarith only [h1,show 0 ≤ (a.size:ℚ) by positivity]
  exact_mod_cast (le_of_mul_le_mul_right h2 a.norm_pos)

def pool : List (Option (Fin a.count)) :=
  (List.ofFn (fun i : Fin a.count => i)).flatMap fun i => List.replicate (a.tickets i) (some i)
def deck := a.pool ++ List.replicate (a.size-a.used) (none : Option (Fin a.count))
theorem deck_length : a.deck.length = a.size := by
  have hp : a.pool.length = a.used := by
    unfold pool used
    rw [List.length_flatMap,List.map_ofFn,List.sum_ofFn]
    simp
  rw [deck,List.length_append,List.length_replicate,hp]
  exact Nat.add_sub_of_le a.used_le

def draw (j : Fin (2 ^ bits a.count)) :=
  interval a.tickets (List.ofFn (fun i : Fin a.count => i)) j.val

theorem draw_eq (j : Fin (2 ^ bits a.count)) :
    a.draw j = a.deck.get (j.cast a.deck_length.symm) := by
  rw [draw,interval_spec]
  change a.pool[j.val]?.getD none = a.deck[j.val]'_
  have ht : j.val < a.deck.length := a.deck_length.symm ▸ (show j.val < a.size from j.isLt)
  rw [show a.deck[j.val] = (a.deck[j.val]?).getD none by rw [List.getElem?_eq_getElem ht];rfl]
  rw [deck]
  by_cases h : j.val < a.pool.length
  · rw [List.getElem?_append_left h]
  rw [List.getElem?_append_right (Nat.le_of_not_gt h), List.getElem?_eq_none (Nat.le_of_not_gt h),
      List.getElem?_replicate]
  split <;> rfl

theorem draw_sum (f : Option (Fin a.count) → ℚ) :
    (∑ j, f (a.draw j)) =
      a.size * f none + ∑ i, (a.tickets i : ℚ) * (f (some i) - f none) := by
  have hsum : (∑ j, f (a.draw j)) = (a.deck.map f).sum := by
    simp only [draw_eq]
    exact get_sum a.deck f a.size a.deck_length.symm
  rw [hsum]
  unfold deck pool
  rw [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,nsmul_eq_mul,
    Nat.cast_sub a.used_le,sum_expand _ a.tickets some f,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,mul_sub,sum_sub_distrib,← sum_mul,← Nat.cast_sum,used]
  ring

theorem norm_le (h1 : ∀ i, a.mass i ≤ 1) : a.norm ≤ 1+p*a.count := by
  have ht : a.total ≤ a.count := by
    have h := sum_le_sum (s:=univ) (fun i _ => h1 i)
    simpa [total] using h
  unfold norm
  linarith only [mul_le_mul_of_nonneg_left ht p_pos.le]

theorem slack (h1 : ∀ i, a.mass i ≤ 1) :
    2*(a.count:ℚ)*a.norm ≤ δ*a.size := by
  have h2 : ((need a.count : ℕ):ℚ) ≤ (a.size:ℚ) := by exact_mod_cast (bits_minimal a.count).1
  have h3 := mul_le_mul_of_nonneg_left (a.norm_le h1) (Nat.cast_nonneg (α:=ℚ) a.count)
  have h4 := (Nat.le_ceil (4000000 * (a.count:ℚ) * (1 + p*a.count))).trans h2
  unfold δ
  linarith only [h4,h3,show 0 ≤ (a.size : ℚ) by positivity]


/-- A pointwise inequality before summation. Rounding down can only hurt
when an alternative was cheaper than stopping. -/
theorem round_loss (i : Fin a.count) {z₀ x T : ℚ} (ht : 0 ≤ T) (hz : z₀ ≤ 2*T)
    (hx : 0 ≤ x) :
    a.norm * ((a.tickets i : ℚ) * (x - z₀)) ≤
        (a.size:ℚ)*p*a.mass i*(x-z₀) + a.norm*(2*T) := by
  let d := (a.size:ℚ)*p*a.mass i - (a.tickets i:ℚ)*a.norm
  have hd : 0 ≤ d := sub_nonneg.mpr (a.round_le i)
  have hd' : d ≤ a.norm := by unfold d; linarith only [a.round_gt i]
  have h1 := mul_le_mul_of_nonneg_left (show z₀-x ≤ 2*T by linarith) hd
  have h2 := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 2*T by linarith)
  unfold d at h1 h2
  linarith only [h1,h2]

theorem rounded_bound (f : Option (Fin a.count) → ℚ) {T : ℚ}
    (ht : 0 ≤ T) (h1 : ∀ i, a.mass i ≤ 1)
    (hz : f none ≤ 2*T) (hx : ∀ i, 0 ≤ f (some i))
    (hd : f none + p * (∑ i, a.mass i * (f (some i) - r*T)) ≤ (r-δ)*T) :
    (∑ j, f (a.draw j)) / (a.size:ℚ) ≤ r*T := by
  apply (div_le_iff₀ (by exact_mod_cast a.size_pos : 0 < (a.size : ℚ))).mpr
  rw [draw_sum]
  apply le_of_mul_le_mul_left _ a.norm_pos
  have sumBound := sum_le_sum (s:=univ) (fun i _ =>
    a.round_loss i ht hz (hx i))
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumBound
  have hsave := mul_le_mul_of_nonneg_right (a.slack h1) ht
  have hraw := mul_le_mul_of_nonneg_left hd (show 0 ≤ (a.size:ℚ) by positivity)
  have affine : ∑ i, (a.size:ℚ)*p*a.mass i*(f (some i)-f none) =
      a.size*p*(∑ i, a.mass i*(f (some i)-r*T)) + a.size*p*a.total*(r*T-f none) := by
    unfold total
    rw [mul_sum,mul_sum,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [affine] at sumBound
  unfold norm at *
  linarith only [sumBound,hsave,hraw]

end Menu
end
end R67
