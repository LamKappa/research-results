import RP.SF167.Conserve
namespace R67.Closure
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {a : X → X → Prop} {w : X → ℚ}
variable {s : State X} {u v x y : X} {t n : ℕ}


def altitude (s : State X) := ∑ u,s.1 u
def heat (s : State X) (u : X) := if 0<s.2.2 u then s.1 u else 0
def hot (s : State X) := ∑ u,heat s u
def downhill (a : X → X → Prop) (s : State X) :=
  (univ : Finset (X × X)).filter fun p => down a s p.1 p.2

omit [DecidableEq X] in
theorem marks (h : Legal a w s) :
    hot s ≤ size X ∧ altitude s ≤ size X ∧ (downhill a s).card ≤ size X := by
  have hh : altitude s≤size X := by
    have ha := sum_le_sum (s:=univ) fun u _ => h.limit u
    rwa [sum_const,card_univ,smul_eq_mul] at ha
  refine ⟨le_trans (sum_le_sum fun u _ => ?_) hh,hh,?_⟩
  · unfold heat;split; exact le_rfl;exact Nat.zero_le _
  have h₁ := card_filter_le (univ : Finset (X × X)) (fun p => down a s p.1 p.2)
  rw [card_univ,Fintype.card_prod] at h₁
  exact h₁.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem heats_up (x : X) : altitude (up s x)=altitude s+1 := by
  have he (u : X) : (up s x).1 u=s.1 u+(if u=x then 1 else 0) := by
    dsimp only [up]
    split <;> simp
  simp only [altitude,he,sum_add_distrib]
  simp

theorem chills (hd : down a s x y) (hc : can s x) (ht : amount a s x y=s.2.2 x) :
    hot (send s x y (amount a s x y)) < hot s := by
  let r := send s x y (amount a s x y)
  have hn : x≠y := by intro h; exact hd.2.ne (congrArg s.1 h.symm)
  have hu (u) : heat r u + (if u=x then s.1 x else 0) ≤
      heat s u + (if u=y then s.1 y else 0) := by
    by_cases he : u=x
    · subst u
      simp [r,send,heat,ht,tag,hn,hc.1]
    by_cases hv : u=y
    · subst u
      have hh : heat r y ≤ s.1 y := by unfold heat;split; exact le_rfl;exact Nat.zero_le _
      rw [ite_eq_right he,ite_eq_left rfl,add_zero]
      exact hh.trans (Nat.le_add_left _ _)
    simp [r,heat,send,tag,he,hv]
  have hh := sum_le_sum (s:=univ) fun u _ => hu u
  simp only [sum_add_distrib] at hh
  have hx : hot r+s.1 x ≤ hot s+s.1 y := by simpa [hot] using hh
  have := hd.2
  change hot r < _
  omega

omit [DecidableEq X] in
theorem down_mono (hd : down a s x y) (hc : can s x) :
    downhill a (send s x y (amount a s x y)) ⊆ downhill a s :=
  fun _ hp => mem_filter.mpr ⟨mem_univ _,falls hd (mem_filter.mp hp).2 hc⟩

omit [DecidableEq X] in
theorem loses (hd : down a s x y) (hc : can s x) (ht : amount a s x y < s.2.2 x) :
    (downhill a (send s x y (amount a s x y))).card < (downhill a s).card := by
  refine card_lt_card ⟨down_mono hd hc,fun hs => ?_⟩
  have he := hs (show (x,y) ∈ downhill a s from mem_filter.mpr ⟨mem_univ _,hd⟩)
  exact closed_edge hd hc ht (mem_filter.mp he).2

end
end R67.Closure
