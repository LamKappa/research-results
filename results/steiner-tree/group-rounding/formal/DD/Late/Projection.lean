import DD.Late.Cherry
import DD.Late.Simultaneous
import DD.Weave.Phase
namespace DD.Late
open KSum Finset Price Budget Twig
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {X : Finset V}
  {z : V} {t : BTree V} {f : Finset V → ℝ} {H d M w : ℝ} {k : ℕ}

/-- Total excess under a two-contact request up to a given height. -/
def request (A : World V ι) (t : BTree V) (w : ℝ) := part A t 2 (13/20*Early.slack t w)

def next (t : BTree V) : ℕ :=
  match t with
  | .fork _ i _ j _ => if inner i && inner j then 4 else 3
  | _ => 3

def dues (A : World V ι) (t : BTree V) (z : V) (d : ℝ) := bothRent A (next t) z t d
def high (A : World V ι) (t : BTree V) (w : ℝ) :=
  if cherry t then (19/1000)*Early.slack t w else request A t w
def low (A : World V ι) (t : BTree V) (m : ℝ) :=
  (δ-massLow m)*space t + if cherry t then e*t.near else bulk A t (next t)

omit [DecidableEq V] in
theorem eligible_next (t : BTree V) : shape (next t) := by
  cases t with
  | tip => exact .inl rfl
  | fork _ i _ j _ => cases h : inner i <;> cases g : inner j <;> simp [next,h,g,shape]

omit [DecidableEq V] in
theorem cherry_next (c : cherry t) : next t = 3 := by
  obtain ⟨_,_,_,_,_,rfl⟩ := cherry_eq c;rfl

theorem phase_base (m : ℝ) :
    (1-θ m)*(δ-massLow m) = max 0 (δ-I m) := by
  have e : (1-θ m)*(δ-massLow m) = δ-min (I m) δ := by
    rw [←clipped];ring
  rw [e,Early.Site.slack_diff,min_comm]

theorem upper_fee (m : A.Region t) (hk : 2 ≤ k) (u : k ≤ 4) (w) :
    request A t w ≤ bulk A t k := by
  refine (crop_le m (by decide : 1 ≤ 2) (by decide) _).trans ?_
  exact (safe_two m).compare (safe_extra m (by omega) u)
    (fun _ _ => more_mono (by omega) hk (Subset.refl _) (spots m _))

theorem truncated (m : A.Region t) (hk : 2 ≤ k) (u : k ≤ 4) (w) :
    request A t w ≤ part A t k (13/20*Early.slack t w) := by
  apply ((safe_two m).cut _).compare ((safe_extra m (by omega) u).cut _)
  intro l _
  unfold Simple.strip
  split
  · exact more_mono (by omega) hk (Subset.refl _) (spots m _)
  · exact le_rfl

theorem Route.direct (h : Route A X z t f H k)
    (dr : 0 ≤ d) (mp : 0 ≤ M) (leg : t.near ≤ M+d) (Ts : labels t ⊆ X) (w : ℝ) :
    let m := A.μ X
    bothRent A k z t d + θ m*request A t w +
      (1-θ m)*((δ-massLow m)*space t + bulk A t k) ≤
    A.bank f (allocation m) + Δ m/3*M + 2/3*A.extra t*Early.slack t w := by
  intro m
  have r0 : 0 ≤ Early.slack t w := le_max_left ..
  have k1 : 2 ≤ k := by rcases h.kind with rfl|rfl <;> decide
  have nn : 0 ≤ A.extra t := Δ_pos _
  have pos : 0 ≤ 2/3*A.extra t*Early.slack t w :=
    mul_nonneg (mul_nonneg (by norm_num) nn) r0
  rcases le_total (I m) δ with a|a
  · have g := h.whole dr mp leg a
    have e : (1-θ m)*(δ-massLow m) = δ-I m :=
      (phase_base m).trans (max_eq_right (sub_nonneg.mpr a))
    have p := mul_le_mul_of_nonneg_left (upper_fee h.receiver k1 h.k4 w) (θ_bounds m).1
    rw [mul_add (1-θ m),←mul_assoc (1-θ m) (δ-massLow m),e,Δ,max_eq_left (sub_nonpos.mpr a)]
    
    dsimp only [m] at p ⊢
    linarith only [g,p,pos]
  · rw [θ_full a];simp only [sub_self,zero_mul,add_zero,one_mul]
    have k0 : 0 ≤ 13/20*Early.slack t w := mul_nonneg (by norm_num) r0
    have p := h.allowed dr mp leg k0
    have l : Δ m ≤ A.extra t :=
      Δ_mono h.receiver.positive (A.rates.toCover.mono Ts)
    have c := mul_le_mul_of_nonneg_right l r0
    have b := mul_nonneg nn r0
    have low := mul_nonneg (le_max_left (0:ℝ) (δ-I m)) (space_bounds h.receiver.legal).1
    have q := truncated h.receiver k1 h.k4 w
    dsimp only [m] at c low ⊢
    linarith only [p,c,b,q,low]

theorem Route.pooled (h : Route A (insert z (labels t)) z t f H (next t))
    (dr : 0 ≤ d) (mp : 0 ≤ M) (leg : t.near ≤ M+d) (nw : 0 ≤ w) :
    let m := A.μ (insert z (labels t))
    dues A t z d + θ m*high A t w + (1-θ m)*low A t m ≤
      A.bank f (allocation m) + Δ m/3*M + 2/3*A.extra t*Early.slack t w := by
  intro m
  by_cases c : cherry t
  · have cap := cherry_next c
    have triple : A.μ (insert z (labels t)) ≤ 3 := by
      obtain ⟨_,i,j,_,_,rfl⟩ := cherry_eq c
      have zU := h.marked
      have iU : i ∈ A.U := h.receiver.left.rep
      have jU : j ∈ A.U := h.receiver.right.rep
      simpa [World.μ] using (Clock.triple_mu_le A.rates.toCover zU iU jU)
    have pos := zero_lt_one.trans_le (A.rates.toCover.lower h.covered h.nonempty)
    have eq : max 0 (δ-I m) = (1-θ m)*e := at_most_three pos triple
    have h' := h
    rw [cap] at h'
    have z := h'.cherry_credit (r:=Early.slack t w) c dr mp leg (le_max_left ..) (slack_bound h.receiver.legal nw)
    rw [dues,cap,high,ite_eq_left c,low,ite_eq_left c,space,zero_first c,sub_zero]
    rw [mul_add (1-θ m),←mul_assoc (1-θ m) (δ-massLow m),phase_base,
      ←mul_assoc (1-θ m) e,←eq]
    dsimp only [m] at z ⊢
    linarith only [z]
  · rw [high,low,ite_eq_right c,ite_eq_right c]
    exact h.direct dr mp leg (subset_insert ..) _
end
end DD.Late
