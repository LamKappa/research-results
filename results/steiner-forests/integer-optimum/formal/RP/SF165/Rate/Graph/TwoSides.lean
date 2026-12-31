import RP.SF165.Rate.Graph.Contract
import RP.SF165.Rate.Graph.JoinSpace

namespace R65.Rate.Graph.Ends
open R67 Finset
noncomputable section
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Ends V E} {S : Finset V} {x y : V} {u b c d : E → Bit}

def restrictTo (G : Ends V E) (S : Finset V) (x : V) :=
  G.rename (fun a => if a ∈ S then a else x)

omit [Fintype V] in
theorem cut_same (G : Ends V E) (hx : x ∉ S) {T : Finset V} (ht : T ⊆ S) :
    (G.restrictTo S x).cut T = G.cut T := by
  apply cut_pull
  intro v
  split
  · rfl
  next hn => exact iff_of_false (fun h => hx (ht h)) fun h => hn (ht h)

theorem complement (G : Ends V E) (S : Finset V) : G.cut Sᶜ = G.cut S := by
  ext i
  simp
  tauto

omit [Fintype V] in
theorem shrink (G : Ends V E) (S : Finset V) (x : V)
    (h : 2 ≤ (G.verts \ S).card) :
    (G.restrictTo S x).verts.card < G.verts.card := by
  have hsub : (G.restrictTo S x).verts ⊆ insert x (G.verts ∩ S) := by
    rw [restrictTo,rename_verts]
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    split
    next he => exact mem_insert_of_mem (mem_inter.mpr ⟨hw,he⟩)
    exact mem_insert_self ..
  have ht := (card_le_card hsub).trans (card_insert_le _ _)
  have he := card_sdiff_add_card_inter G.verts S
  omega

def paste (G : Ends V E) (S : Finset V) (c d : E → Bit) :=
  fun e => if G.a e ∈ S then c e else d e

omit [Fintype V] in
theorem paste_left (hm : ∀ e ∈ G.cut S,c e=d e) {v : V} (hv : v ∈ S) :
    G.parity {v} (G.paste S c d) = G.parity {v} c := by
  apply sum_congr rfl
  intro i hi
  unfold paste
  split
  · rfl
  next hn =>
    apply (hm i _).symm
    have hs := G.mem_cut.mp hi
    simp only [mem_singleton] at hs
    apply G.mem_cut.mpr
    by_cases he : G.b i = v
    · rw [he];tauto
    have hu : G.a i = v := by tauto
    exact (hn (hu.symm ▸ hv)).elim

theorem paste_join (hx : x ∉ S) (hy : y ∉ Sᶜ)
    (hc : (G.restrictTo S x).Join b c) (hd : (G.restrictTo Sᶜ y).Join b d)
    (hm : ∀ e ∈ G.cut S,c e=d e) : G.Join b (G.paste S c d) := by
  intro T
  rw [parity_nodes,parity_nodes]
  apply sum_congr rfl
  intro v _
  by_cases h : v ∈ S
  · rw [paste_left hm h]
    have hh := hc {v}
    rwa [parity,parity,cut_same G hx (singleton_subset_iff.mpr h)] at hh
  have hf : G.paste S c d = G.paste Sᶜ d c := by
    funext i
    simp [paste]
  have ht : ∀ e ∈ G.cut Sᶜ,d e=c e := by rw [complement]; exact fun i hi => (hm i hi).symm
  have hv : v ∈ Sᶜ := mem_compl.mpr h
  rw [hf,paste_left ht hv]
  have hh := hd {v}
  rwa [parity,parity,cut_same G hy (singleton_subset_iff.mpr hv)] at hh

theorem split_tight {y : E → ℚ} (hn : ¬G.Lone b y) :
    ∃ S, G.parity S b = 1 ∧ (∑ i ∈ G.cut S,y i) = 1 ∧
      2 ≤ (G.verts \ S).card ∧ 2 ≤ (G.verts \ Sᶜ).card := by
  unfold Lone at hn
  push Not at hn
  obtain ⟨S,hs,ht,hn⟩ := hn
  have hd {T : Finset V} (he : G.cut T = G.cut S) : 2 ≤ (G.verts \ T).card := by
    by_contra! h
    have hu := (G.cut_flip T).trans he
    rcases (G.verts \ T).eq_empty_or_nonempty with hx|hx
    · have h₁ : G.cut ∅ = ∅ := by ext; simp
      rw [hx,h₁] at hu
      unfold parity at hs
      simp [← hu] at hs
    have hh := card_pos.mpr hx
    obtain ⟨u,h₁⟩ := card_eq_one.mp (show (G.verts \ T).card = 1 by omega)
    have hv : u ∈ G.verts := (mem_sdiff.mp (show u ∈ G.verts \ T by rw [h₁]; simp)).1
    rw [h₁] at hu
    exact hn u (mem_filter.mpr ⟨hv,by unfold parity;rw [hu];exact hs,by rw [hu];exact ht⟩) hu.symm
  exact ⟨S,hs,ht,hd rfl,hd (G.complement S)⟩

end
end R65.Rate.Graph.Ends
