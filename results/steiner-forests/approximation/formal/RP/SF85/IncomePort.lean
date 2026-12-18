import RP.SF85.Entitlement
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}
open Clusters Tracks
open Rates (b₀ b₂ b₃ b₄)
variable {c : Policy g P F T}

namespace Family
variable (w : Family a)

variable {m n : ℕ} {pr : Bool}
variable (hr : r ∈ T) (hu : U ∈ g.active r.old) (hk : a.known (word g U))
    (ho : owners g P F (word g U)={J,J'}) (hn : J≠J')
include hr hu hk ho hn

def Profile (j k m n : ℕ) :=
  m ≤ 2 ∧ (0 < m+n → j ≤ 3 ∨ k ≤ 3) ∧ (0<m → j=2 ∨ k=2) ∧
    (m=2 → j=2 ∧ k=2) ∧ (m+n=2 → j≤3 ∧ k≤3)

omit [DecidableEq D] [Fintype E] in
theorem first_gain (he : (pr=true ↔ 1 < g.x P h (word g U)))
    (hp : Profile (count g P F r J) (count g P F r J') m n) :
    (if pr=true ∧ 0<m+n then b₂/2 else 0) ≤ b₂*w.firstHalf (word g U) := by
  split
  next h =>
    have hx := he.mp h.1
    have hf : 1/2 ≤ w.firstHalf (word g U) := by
      rcases hp.2.1 h.2 with h|h
      · exact w.half hk ho (first_live a.clock hr hu hx ho hn h)
      exact w.half hk (ho.trans (pair_comm ..)) (first_live a.clock hr hu hx
        (ho.trans (pair_comm ..)) (Ne.symm hn) h)
    exact (show b₂/2=b₂*(1/2) by ring).trans_le
      (mul_le_mul_of_nonneg_left hf (by norm_num [b₂]))
  exact mul_nonneg (by norm_num [b₂]) (w.half_nn _)

omit [DecidableEq D] [Fintype E] in
theorem second_gain (he : (pr=true ↔ 1 < g.x P h (word g U)))
    (hp : Profile (count g P F r J) (count g P F r J') m n) :
    (if m=2 ∨ (m=1 ∧ pr=true) then b₃ else 0) ≤ b₃*a.req (extra g P F h T) (word g U) := by
  split
  next hv =>
    have hh : a.req (extra g P F h T) (word g U) = 1 := by
      rcases hv with hm|⟨hm,h'⟩
      · obtain ⟨h₁,h₂⟩ := hp.2.2.2.1 hm
        exact req_pair hk ho (H:=extra g P F h T) ⟨hn,r,hr,U,hu,ho,h₁,.inl h₂⟩
      rcases hp.2.2.1 (by omega) with h₁|h₁
      · exact req_pair hk ho (H:=extra g P F h T) ⟨hn,r,hr,U,hu,ho,h₁,.inr (he.mp h')⟩
      exact req_pair hk (ho.trans (pair_comm ..)) (H:=extra g P F h T)
        ⟨Ne.symm hn,r,hr,U,hu,ho.trans (pair_comm ..),h₁,.inr (he.mp h')⟩
    rw [hh,mul_one]
  exact mul_nonneg (by norm_num [b₃]) (a.req_ok _ _).1

omit hr hu hk ho hn tune in
theorem odds_bound {j k : ℕ} (hp : Profile j k m n) :
    b₄/2^(2-m) ≤ b₄*(odds j*odds k) := by
  obtain ⟨hm,_,h₁,h₂,_⟩ := hp
  have hev : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases hev with rfl|rfl|rfl
  · unfold odds;split_ifs <;> norm_num [b₄]
  · rcases h₁ (by decide) with rfl|rfl <;> unfold odds <;> split_ifs <;> norm_num [b₄] <;> omega
  obtain ⟨rfl,rfl⟩ := h₂ rfl
  norm_num [b₄,odds]

omit [DecidableEq D] [Fintype E] in
theorem third_gain (hp : Profile (count g P F r J) (count g P F r J') m n) :
    (if m+n=2 then b₄/2^(2-m) else 0) ≤ b₄*a.pairAvg w.w (word g U) := by
  split
  next h =>
    obtain ⟨h₁,h₂⟩ := hp.2.2.2.2 h
    exact (odds_bound hp).trans (mul_le_mul_of_nonneg_left
      (pair_lower _ hr hu hk ho hn h₁ h₂) (by norm_num [b₄]))
  exact mul_nonneg (by norm_num [b₄]) (a.pair_nn _ _)

omit [DecidableEq D] [Fintype E] in
theorem bonus_lower (he : (pr=true ↔ 1 < g.x P h (word g U)))
    (hp : Profile (count g P F r J) (count g P F r J') m n) :
    Rates.income pr m n ≤ w.bonus (word g U) :=
  add_le_add (add_le_add (w.first_gain hr hu hk ho hn he hp)
    (second_gain hr hu hk ho hn he hp)) (w.third_gain hr hu hk ho hn hp)

end Family
end Scene
end Season
end Era
end
end R85
