import RP.SF167.TimeEvolve
import RP.SF167.GridClock
namespace Tempo
open R67 QCode
namespace Chart
variable {m : Scale} {c d : Chart} {n : ℕ} {x y : ℚ}

theorem accepts.base (h : c.accepts m x) : (c.grow 0).accepts m x := h.raise 0

theorem zero (m : Scale) (c : Chart) : c.accepts m 0 :=
  fun _ => Narrow.zero _ (by positivity)

theorem nextChart (h : (c.grow n).accepts m x) :
    (c.grow (n+1)).accepts m x := h.weaken (Nat.le_succ n)

theorem wider (h : m=.limbs → OnGrid ((c.grow n).den*2) x)
    (he : m=.limbs → |x| ≤ 4*(2:ℚ)^(c.grow n).bits) :
    (c.grow (n+1)).accepts m x := by
  intro hm
  have hd : (c.grow (n+1)).den=(c.grow n).den*2 := by simp [grow,pow_succ,Nat.mul_assoc]
  have hb : (c.grow (n+1)).bits=(c.grow n).bits+2 := by simp only [grow];omega
  refine ⟨by rw [hd];exact h hm, (he hm).trans ?_⟩
  rw [hb,pow_add]
  exact le_of_eq (by ring)

variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  (g : Net V E D) (P : Finset E) (w : E → ℚ) (e : E)

theorem time_mag (hw : ∀ j,(c.grow n).accepts m (w j)) (he : m=.limbs) :
    |g.timeTo P w e| ≤ (2:ℚ)^(c.grow n).bits := by
  unfold Net.timeTo
  have hh := (hw e he).norm
  rcases g.loads P e with h|h|h
  · rw [h,div_zero,abs_zero];positivity
  · rw [h,div_one];exact hh
  rw [h,abs_div,abs_of_pos (show (0:ℚ)<2 by norm_num)]
  linarith [abs_nonneg (w e)]

theorem time (hw : ∀ j,(c.grow n).accepts m (w j)) :
    (c.grow (n+1)).accepts m (g.timeTo P w e) := by
  apply wider
  · exact fun hm => g.grid_time P (fun j => (hw j hm).exact) e
  intro hm
  linarith [time_mag g P w e hw hm,abs_nonneg (g.timeTo P w e)]

theorem later (hw : ∀ j,(c.grow n).accepts m (w j)) (ha : (c.grow n).accepts m x) :
    (c.grow (n+1)).accepts m (x+g.timeTo P w e) := by
  apply wider
  · intro hm
    exact ((ha hm).exact.lift (Nat.dvd_mul_right ..)).add (g.grid_time P (fun j => (hw j hm).exact) e)
  intro hm
  linarith [abs_add_le x (g.timeTo P w e), (ha hm).norm,time_mag g P w e hw hm,abs_nonneg x]

theorem update (hw : ∀ j,(c.grow n).accepts m (w j)) (i : E) :
    (c.grow (n+1)).accepts m (g.updated P w (g.timeTo P w e) i) := by
  apply wider
  · exact fun hm => g.grid_update P (fun j => (hw j hm).exact) e i
  intro hm
  have h₁ := time_mag g P w e hw hm
  have h₂ := (hw i hm).norm
  unfold Net.updated
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (g.load_nn _ _)]
  linarith [mul_le_mul_of_nonneg_left (g.load_two P i) (abs_nonneg (g.timeTo P w e)),
    abs_nonneg (w i)]

theorem unwrap_item {I : Type} [QCode I] {a : I} {l : List I} (h : a ∈ l)
    {q : ℚ} (hq : q ∈ word a) : q ∈ word l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [word_cons]
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp h with rfl|he
    · exact List.mem_append.mpr (Or.inl hq)
    exact List.mem_append.mpr (Or.inr (ih he))

theorem for_table {I : Type} [QCode I] [Fintype I] (m : Scale) (a : I → ℚ) :
    ∃ d : Chart,d.bits ≤ room m a ∧ ∀ i,d.accepts m (a i) := by
  obtain ⟨d,hd,h⟩ := common m (word a)
  refine ⟨d,hd,fun i => h (a i) ?_⟩
  change a i ∈ word ((Finset.univ:Finset I).serial.map a)
  exact unwrap_item (a:=a i) (List.mem_map_of_mem (Finset.mem_serial.mpr (Finset.mem_univ i))) List.mem_cons_self
end Chart
end Tempo
