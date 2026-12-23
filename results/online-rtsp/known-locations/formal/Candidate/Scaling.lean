import Candidate.RateEnd
import Candidate.RowSigns
namespace OnlineRTSP.Deterministic

def clamp (u : Rat) := min (28/100) (max 0 u)

def ledger (head : Bool) (N b S : Rat) :=
  if N=0 then max 0 b else
    N*unitPrice head (clamp (b/N)) (S/N) + max 0 (b-28/100*N)

theorem fit_left {l : List Row} {head : Bool} (a : Covers l head)
    (x X : Rat) (n : 0 ≤ X) :
    Dominates l x X (unitPrice head (clamp x) X + max 0 (x-28/100)) := by
  by_cases e : x ≤ 0
  · refine (a.2.1 x X n).weaken ?_
    have h : clamp x=0 := by unfold clamp;grind
    rw [h];grind
  by_cases h : x ≤ 28/100
  · refine (a.1 x X (by grind) h n).weaken ?_
    have r : clamp x=x := by unfold clamp;grind
    rw [r];grind
  · refine (a.2.2 x X n).weaken ?_
    have r : clamp x=28/100 := by unfold clamp;grind
    rw [r];grind

theorem ledger_positive {l : List Row} {head : Bool} (h : Covers l head)
    {N S : Rat} (nr : 0 < N) (s : 0 ≤ S) (b : Rat) :
    ∃ a ∈ l, ledger head N b S ≤ a.cost N b S := by
  obtain ⟨u,m,k⟩ := fit_left h (b/N) (S/N) (div_nn nr s)
  have cb : b/N*N=b := Rat.div_mul_cancel (Rat.ne_of_gt nr)
  have cs : S/N*N=S := Rat.div_mul_cancel (Rat.ne_of_gt nr)
  have q : max 0 (b-28/100*N) = N*max 0 (b/N-28/100) := by
    have f : b-28/100*N = N*(b/N-28/100) := by grind
    by_cases p : 0 ≤ b/N-28/100
    · have r := Rat.mul_nonneg (Rat.le_of_lt nr) p
      have eq : max 0 (b/N-28/100) = b/N-28/100 := by grind
      rw [eq];grind
    · have r := Rat.mul_le_mul_of_nonneg_left (show b/N-28/100 ≤ 0 by grind) (Rat.le_of_lt nr)
      have eq : max 0 (b/N-28/100) = 0 := by grind
      rw [eq];grind
  have f : N*rawAt u (b/N) (S/N) = u.cost N b S := by
    unfold rawAt Row.cost
    calc
      _ = u.intercept*N+u.slope*(b/N*N)-u.discount*(S/N*N) := by grind
      _ = _ := by rw [cb,cs]
  have e := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt nr)
  rw [f] at e
  refine ⟨u,m,?_⟩
  unfold ledger
  rw [ite_eq_right (Rat.ne_of_gt nr),q]
  grind

theorem zero_scale {l : List Row} {head : Bool} (h : Covers l head) (b : Rat)
    (signs : ∀ a ∈ l, a.good) :
    ∃ a ∈ l, ledger head 0 b 0 ≤ a.cost 0 b 0 := by
  have existsUnit : ∃ a ∈ l, a.slope=1 := by
    -- A finite list dominating the upper extension everywhere must have
    -- a line of slope one. A failing threshold can be built recursively.
    apply Classical.byContradiction
    intro bad
    have miss : ∀ u ∈ l, u.slope≠1 := fun u m e => bad ⟨u,m,e⟩
    let c := unitPrice head (28/100) 0 - 28/100
    have aux (xs : List Row) (sub : xs ⊆ l) :
        ∃ t : Rat, ∀ y, t ≤ y → ∀ a ∈ xs, rawAt a y 0 < c+y := by
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons a xs ih =>
        obtain ⟨t,w⟩ := ih (fun _ m => sub (.tail _ m))
        have m := sub (List.mem_cons_self ..)
        have d : 0 < 1-a.slope := by
          have u := (signs a m).2.1;have v := miss a m;grind
        let x := (a.intercept-c+1)/(1-a.slope)
        refine ⟨max x t,?_⟩
        intro y g z q
        rcases List.mem_cons.mp q with rfl|q
        · have e := Rat.mul_le_mul_of_nonneg_right (show x ≤ y by grind) (Rat.le_of_lt d)
          unfold x at e
          rw [Rat.div_mul_cancel (Rat.ne_of_gt d)] at e
          unfold rawAt;grind
        · exact w y (by grind) z q
    obtain ⟨t,k⟩ := aux l (fun _ q => q)
    obtain ⟨u,m,a⟩ := h.2.2 t 0 Rat.le_refl
    have f := k t Rat.le_refl u m
    unfold c at f;grind
  have existsZero : ∃ a ∈ l, a.slope=0 := by
    apply Classical.byContradiction
    intro bad
    have miss : ∀ u ∈ l, u.slope≠0 := fun u m e => bad ⟨u,m,e⟩
    let c := unitPrice head 0 0
    have aux (xs : List Row) (sub : xs ⊆ l) :
        ∃ t : Rat, ∀ y, y ≤ t → ∀ a ∈ xs, rawAt a y 0 < c := by
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons a xs ih =>
        obtain ⟨t,w⟩ := ih (fun _ m => sub (.tail _ m))
        have m := sub (List.mem_cons_self ..)
        have d : 0 < a.slope := by
          have u := (signs a m).1;have v := miss a m;grind
        let x := (c-a.intercept-1)/a.slope
        refine ⟨min x t,?_⟩
        intro y g z q
        rcases List.mem_cons.mp q with rfl|q
        · have e := Rat.mul_le_mul_of_nonneg_right (show y ≤ x by grind) (Rat.le_of_lt d)
          unfold x at e
          rw [Rat.div_mul_cancel (Rat.ne_of_gt d)] at e
          unfold rawAt;grind
        · exact w y (by grind) z q
    obtain ⟨t,k⟩ := aux l (fun _ q => q)
    obtain ⟨u,m,a⟩ := h.2.1 t 0 Rat.le_refl
    have f := k t Rat.le_refl u m
    unfold c at f;grind
  by_cases nonneg : 0 ≤ b
  · obtain ⟨u,m,a⟩ := existsUnit
    exact ⟨u,m,by unfold ledger Row.cost;rw [a];grind⟩
  · obtain ⟨u,m,a⟩ := existsZero
    exact ⟨u,m,by unfold ledger Row.cost;rw [a];grind⟩

theorem ledger_covered {l : List Row} {head : Bool} (h : Covers l head)
    (m : l ∈ priceTables) {N S : Rat} (nn : 0 ≤ S) (small : S ≤ N) (b : Rat) :
    ∃ a ∈ l, ledger head N b S ≤ a.cost N b S := by
  by_cases g : 0 < N
  · exact ledger_positive h g nn b
  rw [show N=0 by grind,show S=0 by grind]
  exact zero_scale h b (fun _ v => good_row m v)

end OnlineRTSP.Deterministic
