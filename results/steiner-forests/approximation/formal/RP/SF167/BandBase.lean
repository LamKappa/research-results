import RP.SF167.EncodeTree
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band


def Hit (g : Net V E D) (N : Finset E) (p : V → ℚ) := ∃ F S, g.Gain N p F S

def value (p : V → ℚ) (S : Finset V) := ∑ v ∈ S, p v
def net (p : V → ℚ) (S : Finset V) (c : ℚ) := c - (1-Δ)*value p S
def margin (b : ℚ) := 200000000*b

variable {p' : V → ℚ}
omit [DecidableEq V] in
theorem process (h : g.rooted N x S c) (hp : ∀ v, 0 ≤ p v) :
    Hit g N p ∨ value p S ≤ c + peak p S := by
  obtain ⟨F,hf,hc,hw⟩ := h
  by_cases he : value p S ≤ c + peak p S
  · exact Or.inr he
  left
  have hi := Split.live_sub S p
  have hm := peak_le (U:=Split.live S p) (p:=p) (peak_nn p S)
    (fun _ h => le_peak p (hi h))
  refine ⟨F,Split.live S p,hf,?_,fun _ h => (mem_filter.mp h).2,?_⟩
  · exact fun a ha b hb => g.walk_trans (g.walk_symm (hw _ (hi ha))) (hw _ (hi hb))
  · rw [← Split.sum_surviving (fun v (_ : v ∈ S) => hp v)]
    exact (add_le_add hc hm).trans_lt (lt_of_not_ge he)

omit [DecidableEq V] in
theorem value_nn (hp : ∀ v, 0 ≤ p v) (S : Finset V) : 0 ≤ value p S :=
  sum_nonneg (fun _ _ => hp _)
omit [DecidableEq V] in
theorem value_mono (hp : ∀ v, 0 ≤ p v) (h : S ⊆ T) : value p S ≤ value p T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hp _)
theorem value_sum (hd : Disjoint S T) (p : V → ℚ) :
    value p (S ∪ T) = value p S + value p T := sum_union hd
theorem net_sum (hd : Disjoint S T) (p : V → ℚ) (a b : ℚ) :
    net p (S ∪ T) (a+b) = net p S a + net p T b := by
  unfold net
  rw [value_sum hd]
  ring

omit [DecidableEq V] in
theorem net_cap (hc : value p S ≤ c + peak p S) (hm : peak p S ≤ b) :
    Δ*value p S-b ≤ net p S c := by
  unfold net
  linarith only [hc,hm]
omit [DecidableEq V] in
theorem net_floor (hp : ∀ v, 0 ≤ p v) (hc : 0 ≤ c) :
    -value p S ≤ net p S c := by
  unfold net Δ
  linarith only [hc,value_nn hp S]

def masked (p : V → ℚ) (L : Finset V) (v : V) := if v ∈ L then p v else 0
theorem mask_pos (hp : ∀ v, 0 ≤ p v) (L : Finset V) (v : V) : 0 ≤ masked p L v := by
  unfold masked; split <;> first | exact le_rfl | exact hp _
theorem mask_bill (p : V → ℚ) (L S : Finset V) : value (masked p L) S = value p (S ∩ L) :=
  sum_ite_mem _ _ _
theorem mask_keep (p : V → ℚ) (h : L ⊆ S) : value (masked p L) S = value p L :=
  (mask_bill p L S).trans (by rw [inter_eq_right.mpr h])

theorem unmask (h : Hit g N (masked p L)) : Hit g N p := by
  obtain ⟨F,S,hf,hs,hp,hc⟩ := h
  have he (v) (hv : v ∈ S) : masked p L v = p v := by
    unfold masked
    split
    · rfl
    next hh =>
      have := hp v hv
      simp [masked,hh] at this
  rw [sum_congr rfl he,peak_congr he] at hc
  exact ⟨F,S,hf,hs,fun v hv => (hp v hv).trans_eq (he v hv),hc⟩

def Attach (g : Net V E D) (N : Finset E) (p : V → ℚ) (A : Finset V)
    (x : V) (S : Finset V) (c b : ℚ) :=
  ∃ y ∈ S ∩ A, ∃ R ⊆ S, Disjoint R A ∧ ∃ t ≤ c, g.rooted N x (insert y R) t ∧
    net p R t ≤ net p S c + margin b

end Band
end
end R67.Net
