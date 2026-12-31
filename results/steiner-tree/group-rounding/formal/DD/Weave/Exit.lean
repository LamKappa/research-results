import DD.Weave.Book
import DD.Early.Trigger
import DD.Budget.Dawn
import DD.Tile.Top
import DD.Quad.Match
/-! The exit calculation uses the same external label and the same
realization of the marks. In particular it imposes no independence
assumption on the outside anchor. -/
namespace DD.Weave
open Price Clock Early KSum Twig Reduce Finset Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι} {t : BTree V} {w b R : ℝ}
   {v : V}

def closeCost (t : BTree V) (w : ℝ) (v : V) (b : ℝ) (S : Finset V) :=
  b*(1-missed v S) - clear {v,t.rep} S*(b-min b (Y t w S))

theorem exit_at (h : A.Region t) (hw : 0 ≤ w) (b R : ℝ) (v : V) (S : Finset V) :
    due R t w v b S ≤ (quote S t w).paid + closeCost t w v b S := by
  have k := quote_bound R S h.sorted h.legal hw
  rw [due,out,closeCost]
  by_cases x : v ∈ S
  · apply (min_le_right ..).trans
    simp [fee,x,missed,clear,k.open_le]
  by_cases y : t.rep ∈ S
  · apply (min_le_right ..).trans
    simp [fee,x,missed,clear,y,k.open_le]
  simp only [fee,x,not_false_eq_true,ite_false,clear,disjoint_insert_left,
    disjoint_singleton_left,y,and_self,ite_true,missed,Y,one_mul,sub_zero,mul_one,
    sub_sub_cancel]
  rw [←min_add_add_left]
  rw [min_comm ((table R S t).edge w).c]
  exact min_le_min (add_le_add k.open_le le_rfl) (k.close_le y)

theorem saving_at (h : A.Region t) (hw : 0 ≤ w) (b : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    p l * max 0 (slack t w-b) ≤ A.mean l (fun S => max 0 (Y t w S-b)) := by
  rw [←hit_law h,←Lin.times]
  apply A.lower hl
  intro S _
  rcases hit_values t S with m|m
  · rw [m,zero_mul];exact le_max_left ..
  · rw [clipped h hw S m,m,one_mul]

theorem closed_upper (h : A.Region t) (hv : v ∈ A.U) (hw : 0 ≤ w) (b : ℝ)
    {l : ℝ} (hl : 0 ≤ l) :
    A.mean l (closeCost t w v b) ≤
      density 0 1 l*b + q l^2*wsum A t w l - density 0 2 l*max 0 (slack t w-b) := by
  let F (S) := b-min b (Y t w S)
  let C := clear {v,t.rep}
  have z : Antitone F := fun _ _ le => sub_le_sub_left (min_le_min le_rfl (raw_mono t w le)) _
  have v1 := A.positive_down hl (clear_anti {v,t.rep}) z
  have c : q l^2 ≤ A.mean l C := by
    have p := Four.pair_clear A.rates.toCover hv h.rep l
    exact (le_add_of_nonneg_right (excess_nn A.rates.toCover hl hv h.rep)).trans_eq p.symm
  have lower := A.nn hl (f:=F) (fun _ _ => sub_nonneg.mpr (min_le_left ..))
  have m := (mul_le_mul_of_nonneg_right c lower).trans v1
  change q l^2*A.mean l F ≤ _ at m
  have identity : A.mean l F = b-wsum A t w l + A.mean l (fun S => max 0 (Y t w S-b)) := by
    have g : F = (fun S => b-Y t w S + max 0 (Y t w S-b)) := by
      funext S;rw [Site.slack_diff];dsimp [F];ring
    rw [g,Lin.add,Lin.sub,A.const];rfl
  rw [identity] at m
  have j := mul_le_mul_of_nonneg_left (saving_at h hw b hl) (sq_nonneg (q l))
  unfold closeCost
  rw [Lin.sub,Lin.mul,Lin.sub,A.const,missPrice A hv]
  unfold F at m
  dsimp only [density]
  norm_num only
  unfold q at m j ⊢
  linarith only [m,j]

def outside (t : BTree V) (w b : ℝ) :=
  b*h^2/2-L*(w+t.near)+tau*slack t w - (L+tau)*max 0 (slack t w-b)

theorem early_exit (h : A.Region t) (hv : v ∈ A.U) (hw : 0 ≤ w) (b : ℝ) :
    A.first (closeCost t w v b) ≤ Budget.early (psi A t w) + outside t w b := by
  let f := fun l => density 0 1 l*b+q l^2*wsum A t w l-density 0 2 l*max 0 (slack t w-b)
  have u : A.first (closeCost t w v b) ≤ Budget.early f :=
    Budget.compare (fixed_cont ..) (by dsimp only [f,wsum];fun_prop)
      (fun _ r => closed_upper h hv hw b r.1.le)
  refine u.trans_eq ?_
  have eq : f = fun l => psi A t w l + (density 0 1 l*b - density 0 3 l*(w+t.near) +
      density 1 2 l*slack t w - density 0 2 l*max 0 (slack t w-b)) := by
    funext l;dsimp only [f,psi,density];ring
  rw [eq,Lin.add]
  simp only [Lin.add,Lin.times,Lin.sub,book1,book2,book3,book4]
  rw [outside];ring
end
end DD.Weave
