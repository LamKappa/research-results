import StaticCore.StateWidth
namespace OnlineRTSP.Polytope
open Network

variable {I : Type} {l : List I} {r B : Rat} {T j : Nat} {a b : Ellipsoid I} {v : Vec I}

structure WholeState (l : List I) (B r : Rat) (T j : Nat) (a : Ellipsoid I) : Prop where
  triangle : Sized l B r T j a
  off : ∀ i, i ∉ l → ∀ k ∈ l, a.shape i k=0
  center : ∀ i, width (a.center i) ≤ entryBits (unitBudget l.length B r T) j
  matrix : ∀ i k, width (a.shape i k) ≤ entryBits (unitBudget l.length B r T) j

theorem whole_initial [DecidableEq I] (l : List I) (B r : Rat) (T : Nat) :
    WholeState l B r T 0 (initial I l.length B) := by
  have z : width (radiusSq l.length B) ≤ 2*unitBudget l.length B r T := by
    have := init_width l.length B;unfold unitBudget budgetBits;omega
  have n := width_pos (radiusSq l.length B)
  refine ⟨sized_start l B r T,?_,?_,?_⟩
  · intro i out k m
    have neq : i≠k := by intro eq;subst i;contradiction
    simp [initial,scalar,neq]
  · intro i
    change width 0 ≤ _
    rw [width_zero,entryBits,Nat.zero_mul];omega
  · intro i k
    simp only [initial,scalar,entryBits,Nat.zero_mul]
    split
    · omega
    · rw [width_zero];omega

theorem inactive {i : I} (w : WholeState l B r T j a) (no : i ∉ l) (z : Vec I) (s k : Rat) :
    axis l a.shape z s k i=0 := by
  have t : mv l a.shape z i=0 := by
    refine Eq.trans ?_ (all_zero l)
    apply sumOn_congr;intro e m;rw [w.off _ no _ m,Rat.zero_mul]
  simp only [axis,snap,t,Rat.div_def,Rat.zero_mul]
  rw [show (0:Rat).floor=0 by rfl,Rat.intCast_zero,Rat.zero_mul]

theorem next_grid (w : WholeState l B r T j a) (pr : 0 < r) (t : j ≤ T)
    (v : Vec I) {s : Rat}
    (ok : safeDirection l a.shape (axis l a.shape v s (pace l.length*r)) (pace l.length) r=true) :
    WholeState l B r T (j+1) (advance a (pace l.length) (axis l a.shape v s (pace l.length*r))) := by
  let h := axis l a.shape v s (pace l.length*r)
  have pay := pace_width l.length
  have big : width (pace l.length)+10 ≤ unitBudget l.length B r T := by
    unfold unitBudget budgetBits;omega
  have ⟨v1,v2⟩ := factor_width (pace l.length)
  have cap (i) : width (h i) ≤ 8*unitBudget l.length B r T := by
    by_cases m : i ∈ l
    · exact axis_valid w.triangle pr t ok m
    · unfold h;rw [inactive w m,width_zero];omega
  refine ⟨any_move w.triangle (fun i _ => cap i),?_,?_,?_⟩
  · intro i outside k m
    change growth (pace l.length) * a.shape i k - shrink (pace l.length) * h i*h k=0
    have off : h i=0 := inactive w outside .. 
    rw [off,w.off _ outside _ m];grind
  · intro i
    have q := width_mul (pace l.length) (h i)
    have p := width_sub (a.center i) (pace l.length*h i)
    have y := w.center i;have c := cap i
    change width (a.center i-pace l.length*h i) ≤ _
    unfold entryBits at y ⊢;rw [Nat.succ_mul j];omega
  · intro i k
    let a1 := growth (pace l.length)
    let a2 := shrink (pace l.length)
    have w1 := width_mul a1 (a.shape i k)
    have w2 := width_mul a2 (h i)
    have w3 := width_mul (a2*h i) (h k)
    have w4 := width_sub (a1*a.shape i k) (a2*h i*h k)
    have ci := cap i;have ck := cap k
    have b := w.matrix i k
    change width (a1*a.shape i k-a2*h i*h k) ≤ _
    unfold entryBits at b ⊢
    rw [Nat.succ_mul j]
    unfold a1 a2 at *
    omega

theorem reached_bits [DecidableEq I] (rp : 0 < r) {query : Separator I}
    (history : Reached l r query (initial I l.length B) j a) (time : j ≤ T) :
    WholeState l B r T j a := by
  induction history with
  | start => exact whole_initial ..
  | step _ _ go ih =>
    simp only [cutStep] at go
    split at go
    · split at go
      · rename_i guard
        obtain rfl := Option.some.inj go
        exact next_grid (ih (by omega)) rp (by omega) _ guard
      · contradiction
    · contradiction

/-- All materialized entries, including coordinates in the ambient list
    but outside this call's active variable set. -/
theorem stored_entries [DecidableEq I] (rp : 0 < r) {query : Separator I}
    (history : Reached l r query (initial I l.length B) j a)
    (time : j ≤ attempts l.length B r) :
    (∀ i, width (a.center i) ≤ sweepSize l.length B r) ∧
    (∀ i k, width (a.shape i k) ≤ sweepSize l.length B r) := by
  have h := Nat.le_trans time (loop_cap ..)
  have t := reached_bits rp history h
  exact ⟨fun i => Nat.le_trans (t.center _) (size_monotone _ h),
    fun i k => Nat.le_trans (t.matrix _ _) (size_monotone _ h)⟩

end OnlineRTSP.Polytope
