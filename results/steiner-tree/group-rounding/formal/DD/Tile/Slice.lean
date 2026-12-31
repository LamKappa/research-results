import DD.Tile.Nodes

namespace DD.Tile
noncomputable section
open Finset

namespace Flat
variable {H : Finset Line} {x : Point} {f g : Point → ℝ}

theorem r : Flat H x Point.r := fun _ _ _ _ _ _ _ => rfl
theorem p : Flat H x Point.p := fun _ _ _ _ _ _ _ => rfl
theorem const (k : ℝ) : Flat H x (fun _ => k) :=
  fun _ _ _ _ _ _ _ => by ring
theorem add (a : Flat H x f) (b : Flat H x g) :
    Flat H x (fun y => f y + g y) := by
  intro y z t h k ht lt
  dsimp only
  rw [a y z t h k ht lt,b y z t h k ht lt];ring
theorem sub (a : Flat H x f) (b : Flat H x g) :
    Flat H x (fun y => f y - g y) := by
  intro y z t h k ht lt
  dsimp only
  rw [a y z t h k ht lt,b y z t h k ht lt];ring
theorem scale (k : ℝ) (a : Flat H x f) :
    Flat H x (fun y => k*f y) := by
  intro y z t h w ht lt
  dsimp only
  rw [a y z t h w ht lt];ring

theorem positive {c : Line} (hc : c ∈ H) :
    Flat H x (fun y => max 0 (c.atP y)) := by
  intro y z t a b ht lt
  dsimp only
  rw [Line.middle]
  rcases le_total 0 (c.atP x) with h|h
  · have p := (a c hc).1 h
    have q := (b c hc).1 h
    rw [max_eq_right p,max_eq_right q,max_eq_right (add_nonneg (mul_nonneg ht p)
      (mul_nonneg (sub_nonneg.mpr lt) q))]
  · have p := (a c hc).2 h
    have q := (b c hc).2 h
    rw [max_eq_left p,max_eq_left q,max_eq_left
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht p)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lt) q))]
    ring

theorem absolute {c : Line} (hc : c ∈ H) : Flat H x (fun y => |c.atP y|) := by
  have l : Flat H x c.atP := fun y z t _ _ _ _ => c.middle y z t
  have eq : (fun y => |c.atP y|) = (fun y => 2 * max 0 (c.atP y) - c.atP y) := by
    funext y;rcases le_total 0 (c.atP y) with h|h
    · rw [abs_of_nonneg h,max_eq_right h];ring
    · rw [abs_of_nonpos h,max_eq_left h];ring
  rw [eq];exact ((positive hc).scale 2).sub l

end Flat

structure Weights (j : ℕ) (t r q : ℝ) (w : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  mass : total (mesh j) w (fun _ => 1) = t
  rise : total (mesh j) w Point.r = r
  gap : total (mesh j) w Point.p = q
  abs : ∀ c ∈ grid j, ∀ f : ℝ → ℝ, (f = (fun z => max 0 z) ∨ f = (fun z => |z|)) →
    total (mesh j) w (fun y => f (c.atP y)) = f (c.a*r+c.b*q+c.c*t)
  sign : ∀ c ∈ grid j, (∀ i < (mesh j).length, 0 < c.test (node (mesh j) i) → w i = 0) ∨
    (∀ i < (mesh j).length, c.test (node (mesh j) i) < 0 → w i = 0)

theorem weights {j : ℕ} (hj : j ≤ 6) {t r q : ℝ} (hr : 0 ≤ r) (rt : r ≤ t)
    (lo : (low j:ℝ)*t ≤ q) (hi : q ≤ (roof j:ℝ)*t) :
    ∃ w, Weights j t r q w := by
  have ht := hr.trans rt
  rcases ht.eq_or_lt with e|h
  · subst t
    have := le_antisymm rt hr
    have hz : q = 0 := le_antisymm (by simpa using hi : q ≤ 0) (by simpa using lo)
    subst q; subst r
    refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_,?_,?_,?_⟩
    · simp [total]
    · simp [total]
    · simp [total]
    · rintro c _ _ (rfl|rfl) <;> simp [total]
    · intro c _;left;intros;rfl
  let x : Point := ⟨r/t,q/t⟩
  have m : Inside (low j) (roof j) x :=
    ⟨div_nonneg hr ht,(div_le_one h).mpr rt,(le_div_iff₀ h).mpr lo,(div_le_iff₀ h).mpr hi⟩
  obtain ⟨v,hv⟩ := Mix.exists_mix (frame j) (pass hj).2 m
  let w : ℕ → ℝ := fun i => t*v i
  have pull (f) (a : Flat (grid j).toFinset x f) :
      total (mesh j) w f = t * f x := by
    rw [←hv.sum f a];simp only [w,total,mul_sum,mul_assoc]
  refine ⟨w, fun i => mul_nonneg ht (hv.nn i),?_,?_,?_,?_,?_⟩
  · rw [pull _ (Flat.const _), mul_one]
  · rw [pull _ Flat.r]
    exact mul_div_cancel₀ r h.ne'
  · rw [pull _ Flat.p]
    exact mul_div_cancel₀ q h.ne'
  · intro c hc f hf
    have a : c ∈ (grid j).toFinset := List.mem_toFinset.mpr hc
    have scale : t*c.atP x = c.a*r+c.b*q+c.c*t := by
      dsimp only [Line.atP,x];field_simp
    rw [← scale]
    rcases hf with rfl|rfl
    · rw [pull _ (Flat.positive a),mul_max_of_nonneg _ _ ht,mul_zero]
    · dsimp only;rw [pull _ (Flat.absolute a),abs_mul,abs_of_pos h]
  · intro c hc
    have cm := List.mem_toFinset.mpr hc
    rcases le_total (c.atP x) 0 with neg|pos
    · left;intro i hi gt
      by_cases vv : v i = 0
      · simp [w,vv]
      · have il := (hv.same i hi vv c cm).2 neg
        rw [Point.atQ] at il
        exact (gt.not_ge (by exact_mod_cast il)).elim
    · right;intro i hi gt
      by_cases vv : v i = 0
      · simp [w,vv]
      · have il := (hv.same i hi vv c cm).1 pos
        rw [Point.atQ] at il
        exact (gt.not_ge (by exact_mod_cast il)).elim

end
end DD.Tile
