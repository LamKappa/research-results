import RP.SF165.Rate.Graph.EvenHull
import RP.SF165.Rate.Graph.Read

namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V] [Fintype E]
   {G : Ends V E} {v : E → M} {x : E → ℚ} {h : E}

def Box (v : E → M) (h : E) (x : E → ℚ) :=
  x h = 1 ∧ (∀ e, e ≠ h → 1/3 ≤ x e ∧ x e ≤ 2/3) ∧
    ∀ e f, v e + v f = v h → x e + x f = 1

omit [Fintype E] in
theorem flip_range {b : E → Bit} {i : E} {q : ℚ} (h : q ≤ x i) (hu : x i ≤ 1-q) :
    q ≤ flip b x i := by
  unfold flip; split <;> linarith only [h,hu]

omit [Fintype E] in
theorem sum_thirds (A : Finset E) (f : E → ℚ) (hc : 3 ≤ A.card)
    (h : ∀ i ∈ A, 1/3 ≤ f i) : 1 ≤ ∑ i ∈ A,f i := by
  have hx := sum_le_sum (s:=A) h
  rw [sum_const,nsmul_eq_mul] at hx
  have hh : (3:ℚ) ≤ A.card := by exact_mod_cast hc
  linarith only [hh,hx]

theorem Code.box_hull (c : Code G v) (hx : Box v h x) : InHull G x := by
  have hw (i) : 0 ≤ x i ∧ x i ≤ 1 := by
    rcases eq_or_ne i h with rfl|he
    · rw [hx.1];exact ⟨zero_le_one,le_rfl⟩
    constructor <;> linarith only [hx.2.1 i he]
  apply hull_of hw
  intro b S hb
  have hn : (G.cut S).Nonempty := by by_contra! he; simp [Ends.parity,he] at hb
  have ht := c.three hn
  have hp (i) (hi : i ≠ h) : 1/3 ≤ flip b x i :=
    flip_range (hx.2.1 i hi).1 (by linarith only [hx.2.1 i hi])
  by_cases hm : h ∈ G.cut S
  · rw [← sum_erase_add _ _ hm]
    have hA (i) (hi : i ∈ (G.cut S).erase h) := hp _ (mem_erase.mp hi).1
    rcases bit_cases (b h) with h₀|h₀
    · have hs := sum_nonneg (s:=(G.cut S).erase h)
        (fun i hi => (show (0:ℚ) ≤ 1/3 by norm_num).trans (hA i hi))
      simpa [flip,h₀,hx.1] using hs
    have hu : flip b x h = 0 := by simp [flip,h₀,hx.1]
    rw [hu,add_zero]
    by_cases he : 3 ≤ ((G.cut S).erase h).card
    · exact sum_thirds _ _ he hA
    have he' : ((G.cut S).erase h).card = 2 := by have hd := card_erase_of_mem hm; omega
    obtain ⟨i,j,hij,hp'⟩ := card_eq_two.mp he'
    have hv := c.zero S
    rw [← sum_erase_add _ _ hm,hp',sum_pair hij] at hv
    have ht' := hx.2.2 i j (opposite.mp hv)
    unfold Ends.parity at hb
    rw [← sum_erase_add _ _ hm,hp',sum_pair hij,h₀] at hb
    have hbi : b i=b j := opposite.mp (add_right_cancel (hb.trans (zero_add _).symm))
    rw [hp',sum_pair hij]
    unfold flip
    rw [hbi]
    split <;> linarith only [ht']
  exact sum_thirds _ _ ht fun i hi => hp i fun he => hm (he ▸ hi)

variable [Fintype V]

theorem Code.read_law (c : Code G v) (hx : InHull G x) :
    ∃ p : Law (M →ₗ[Bit] Bit), ∀ i, p.avg (fun f => oneBit (f (v i))) = x i := by
  obtain ⟨p,hp,hu⟩ := even_law hx
  let f := fun a => if h : G.Even a then (c.even_read h).choose else 0
  refine ⟨p.map f,?_⟩
  intro i
  rw [Law.map_avg,← hu i]
  apply p.congr
  intro j hj
  simp only [f,dite_eq_left (hp j hj),(c.even_read (hp j hj)).choose_spec]

theorem Code.realbox (c : Code G v) (hx : Box v h x) :
    ∃ p : Law (M →ₗ[Bit] Bit), p.Supports (fun f => f (v h) = 1) ∧
      ∀ i, p.avg (fun f => oneBit (f (v i))) = x i := by
  obtain ⟨p,hp⟩ := c.read_law (c.box_hull hx)
  exact ⟨p,pinned (p:=p) (b:=1) (f:=fun f : M →ₗ[Bit] Bit => f (v h)) ((hp h).trans hx.1),hp⟩

end
end R65.Rate.Graph
