import RP.SF165.Rate.Graph.Visible
import RP.SF165.Rate.Graph.Outside

namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M}
  {h g e : E} {S : Finset V}

def wallsOn (v : E → M) (h : E) (A : Finset E) := A.filter (Buddy v h)

theorem Code.toggle (c : Code G v) (h : E) :
    ∃ f : M →ₗ[Bit] Bit, f (v h)=0 ∧ (∀ i,Buddy v h i → f (v i)=1) ∧
      ∀ i ∈ spine v h, f (v i)=0 := by
  let d := c.gauges h
  refine ⟨d.aggregate (fun _ => True),d.root _,?_,?_⟩
  · intro i hi
    obtain ⟨T,hs,he⟩ := c.wall_iff.mp hi
    exact (d.on_wall c _ hs he).trans (ite_eq_left trivial)
  intro i hi
  obtain ⟨Z,hz⟩ := c.spine_iff.mp hi
  rw [d.bridge_read c _ hz,ite_eq_left trivial,bits_add]

theorem one_wall_impossible (c : Code G v)
    (h₀ : (visible v h (G.cut S)).card ≤ 1)
    (h₁ : (wallsOn v h (G.cut S)).card = 1) : False := by
  have he (i) (hi : i ∈ G.cut S) : v i ∈ whole v h := by
    by_contra hn
    have ht := visible_pair (v:=v) (h:=h) (A:=G.cut S)
      (by rw [c.zero]; exact zero_mem _) ⟨i,visible_mem.mpr ⟨hi,hn⟩⟩
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp h₁
  obtain ⟨hf,hw⟩ := mem_filter.mp (show a ∈ wallsOn v h (G.cut S) by rw [ha];simp)
  obtain ⟨f,hh,hb,hg⟩ := c.toggle h
  have hsum : ∑ i ∈ G.cut S, f (v i) = 0 := by rw [←map_sum,c.zero,map_zero]
  have hx (i) (hi : i ∈ G.cut S) (hne : i ≠ a) : f (v i)=0 := by
    by_cases eq : i=h
    · subst i; exact hh
    have hn : ¬Buddy v h i := by
      intro hu
      have h : i ∈ wallsOn v h (G.cut S) := mem_filter.mpr ⟨hi,hu⟩
      exact hne (mem_singleton.mp (ha ▸ h))
    exact hg i (mem_filter.mpr ⟨mem_univ _,fun h' => (mem_rim.mp h').elim eq hn,he _ hi⟩)
  rw [sum_eq_single a hx (fun h => (h hf).elim),hb _ hw] at hsum
  exact one_ne_zero hsum

theorem no_walls (c : Code G v)
    (hn : 2*(wallsOn v h (G.cut S)).card + (visible v h (G.cut S)).card < 4) :
    ∀ e ∈ G.cut S,¬Buddy v h e := by
  intro i hi hB
  have he := card_pos.mpr (show (wallsOn v h (G.cut S)).Nonempty from
    ⟨i,mem_filter.mpr ⟨hi,hB⟩⟩)
  exact one_wall_impossible c (h:=h) (S:=S) (by omega) (by omega)

end
end R65.Rate.Graph
