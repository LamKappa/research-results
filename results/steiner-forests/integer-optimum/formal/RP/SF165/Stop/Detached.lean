import RP.SF165.Stop.Bypass
import RP.SF165.Stop.Rent

/-! A bypass leaves at most the isolated interior of the lifted
channel to pay. When older contacts have removed a branch already,
the surviving interior charge can only be smaller. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {P G J : Finset E} {u z a₀ b₀ : V} {e : E}

variable {W : Finset V}

omit [Fintype V] in
theorem switch (hf : g.forest F) (hr : R ⊆ F) (hm : M ⊆ W)
    (h : Channel g F S W p x y a T)
    (hw : g.walk R x y) (hxy : g.overlay.walk (link g H (R \ T) (insert x M)) x y)
    (hu : u ∈ W) (hv : v ∈ W)
    (h₀ : g.overlay.walk (link g H R M) u v) :
    g.overlay.walk (link g H (R \ T) (insert x M)) u v :=
  rejoin (subset_insert _ _) (bypass h.material hr hw)
    (fun _ hz => layer_path hf hr hw h hxy (hm hz))
    (layer_path hf hr hw h hxy hu) (layer_path hf hr hw h hxy hv) h₀

theorem detached (hf : g.forest F) (hr : R ⊆ F) (hm : M ⊆ W)
    (h : Channel g F S W p x y a T)
    (hw : g.walk R x y) (hxy : g.overlay.walk (link g H (R \ T) (insert x M)) x y)
    (hq : ∀ v, 0 ≤ q v) (hp : ∀ v ∈ S, q v ≤ p v) :
    g.bill (R \ T) + rent g.overlay (link g H (R \ T) (insert x M)) S q + a ≤
    g.bill R + rent g.overlay (link g H R M) S q := by
  let Z := link g H (R \ T) (insert x M)
  let detached := fun v => g.walk R x v ∧ ¬g.overlay.walk Z x v
  obtain ⟨B,hb,hi,he⟩ := realize g.overlay Z S hq
  let I := B.filter detached
  have hI : I ⊆ B := filter_subset _ _
  have hL (v) (hv : v ∈ I) := (mem_filter.mp hv).2.1
  have hN (v) (hv : v ∈ I) := (mem_filter.mp hv).2.2
  have h₀ : g.independent (F \ T) I := by
    intro u hu v hv he'
    have h₁ := g.walk_trans (g.walk_symm (hL u hu)) (hL v hv)
    exact hi _ (hI hu) _ (hI hv) (given g H _ (restrict_path hf hr h₁ he'))
  have h₁ (v) (hv : v ∈ I) (h' : g.walk (F \ T) x v) : False :=
    hN v hv (given g H _ (restrict_path hf hr (hL v hv) h'))
  have h₂ (v) (hv : v ∈ I) (h' : g.walk (F \ T) y v) : False :=
    hN v hv (g.overlay.walk_trans hxy (given g H _
      (restrict_path hf hr (g.walk_trans (g.walk_symm hw) (hL v hv)) h')))
  have hb₀ := h.prices I (hI.trans hb) h₀ (fun _ hv => g.lift_walk (hL _ hv) hr) h₁ h₂
  have hb₁ : (∑ v ∈ I, q v) ≤ ∑ v ∈ I, p v :=
    sum_le_sum fun _ hv => hp _ (hb (hI hv))
  have hsub (v) (hv : v ∈ B \ I) (hh : g.walk R x v) : g.overlay.walk Z x v := by
    by_contra hn
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hh,hn⟩)
  have hkeep : g.overlay.independent (link g H R M) (B \ I) := by
    intro u hu v hv he'
    exact hi _ (mem_sdiff.mp hu).1 _ (mem_sdiff.mp hv).1
      (rejoin (subset_insert x M) (bypass h.material hr hw)
        (fun _ hz => layer_path hf hr hw h hxy (hm hz))
        (hsub _ hu) (hsub _ hv) he')
  have hb₂ := lower (sdiff_subset.trans hb) hkeep q
  rw [sum_sdiff_eq_sub hI] at hb₂
  have ht := g.bill_diff (h.material.trans (g.path_min hw hr))
  change g.bill (R \ T) + rent g.overlay Z S q + a ≤ _
  linarith only [he,hb₀,hb₁,hb₂,ht]

end
end R65.Stop.NetCost
