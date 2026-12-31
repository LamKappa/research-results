import DD.Late.Work
import DD.Late.Triple
import DD.Late.Arm
/-! The complete clipped transfer to a two-leaf receiver, not just its
unclipped contact probability. -/
namespace DD.Late
open KSum Finset Twig Clock Price Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι} {t : BTree V}
   {z : V} {f : Finset V → ℝ} {H d M r : ℝ}

theorem full_cherry (h : A.Region t) (c : cherry t) :
    0 ≤ interference A 3 t.rep {Early.trigger t} ∧
    interference A 3 t.rep {Early.trigger t} ≤ A.extra t/3 := by
  obtain ⟨v,i,j,a,b,rfl⟩ := cherry_eq c
  have p := (full_pair (A:=A) (b:=i) (c:=j) h.left.rep h.right.rep).2.2
  have ne := costs (A:=A) (i:=i) h.left.rep 3 {j}
  have e := rep_first h.sorted
  rw [e]
  simp only [World.extra,World.rate,labels_fork,labels_tip,singleton_union]
  exact ⟨ne.1,p⟩

omit [DecidableEq V] in
theorem zero_first (c : cherry t) : distance t = 0 := by
  obtain ⟨_,_,_,_,_,rfl⟩ := cherry_eq c
  simp [distance,step,inner]

theorem cut_cherry (A : World V ι) (t : BTree V) (c : cherry t) (z : V) (m : ℝ) :
    cutInterest A 3 z t m = fun l =>
      max 0 (interference A 3 z (labels t) - Δ m/3)*upto t.near l := by
  funext l
  rw [cutInterest,flat_cherry c,upto]
  split
  · rw [mul_one]
  · rw [no_cost,mul_zero,max_eq_left (sub_nonpos.mpr
        (div_nonneg (Δ_pos _) (by norm_num)))]

theorem Route.cherry_credit
    (h : Route A (insert z (labels t)) z t f H 3)
    (c : cherry t) (dr : 0 ≤ d) (mp : 0 ≤ M) (leg : t.near ≤ M+d)
    (r0 : 0 ≤ r) (rr : r ≤ t.near) :
    let m := A.μ (insert z (labels t))
    2 * max 0 (δ-I m)*t.near + bothRent A 3 z t d + (19/1000)*θ m*r ≤
      A.bank f (allocation m) + Δ m/3*M + 2/3*A.extra t*r := by
  intro m
  let cash := max 0 (interference A 3 z (labels t) - Δ m/3)
  let gain := 19/1000*θ m - 2/3*A.extra t
  let w := 2*max 0 (δ-I m)+cash
  have nx := t.near_nonneg h.receiver.legal
  have u := room h.kind h.receiver h.marked dr mp leg m
  rw [cut_cherry _ _ c,Lin.mul,paid_upto nx] at u
  have u' : bothRent A 3 z t d ≤ cash*t.near + Δ m/3*M := u
  have price : (w+max 0 gain)*t.near ≤ A.bank f (allocation m) := by
    have F0 : 0 ≤ allocation m := le_max_left ..
    have w0 : 0 ≤ w+max 0 gain :=
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) (le_max_left ..))
        (le_max_left ..)) (le_max_left ..)
    have out : Budget.Bound (A.cutback f (allocation m)) H (allocation m) :=
      ⟨fun _ _ lt => by rw [World.cutback,h.safe.beyond lt,min_eq_right F0],
        fun _ l => ⟨le_min F0 (h.safe.bound l).1,min_le_left ..⟩⟩
    rw [show (w+max 0 gain)*t.near =
      width (fun l => (w+max 0 gain)*upto t.near l) by rw [Lin.mul,paid_upto nx]]
    refine ((Budget.Bound.bar t.near).scale w0).compare out ?_
    intro l hl
    rw [upto];split
    · rename_i e
      rw [mul_one]
      have touch := h.holds l
      rw [flat_cherry c,ite_eq_left e] at touch
      obtain ⟨v,i,j,a,b,rfl⟩ := cherry_eq c
      have sub := h.receiver
      have see : labels (.fork v (.tip i) a (.tip j) b) = {i,j} := by simp
      rw [see] at touch
      have s := cherry_mass touch h.safe hl h.marked (b:=i) (c:=j) sub.left.rep sub.right.rep
      dsimp only [w,cash,gain,m,World.extra,World.rate]
      rw [see]
      simp only at s
      rcases max_choice 0 (19/1000*θ (A.μ {z,i,j})-2/3*Δ (A.μ {i,j})) with e|e
      · rw [e,add_zero];exact s.1
      · rw [e];linarith only [s.2]
    · rw [mul_zero];exact out.nonneg hl
  have z := (mul_le_mul_of_nonneg_right (le_max_right 0 gain) r0).trans
    (mul_le_mul_of_nonneg_left rr (le_max_left ..))
  dsimp only [w] at price
  have y : (19/1000*θ m - 2/3*A.extra t)*r ≤ max 0 gain*t.near := z
  linarith only [price,u',y]

end
end DD.Late
