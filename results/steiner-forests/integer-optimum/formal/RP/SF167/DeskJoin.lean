import RP.SF167.DeskClaim
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E} {u₀ : V}


def candidates (g : Net V E D) (A : Finset V) (v : V) (f : Claim V E) :=
  A.filter fun u => g.walk f.items u v

def part (g : Net V E D) (p : V → ℚ) (A : Finset V) (v : V) (f : Claim V E) (u : V) :
    Claim V E :=
  let G := through g f.items (prize (f.names \ A) p) v u
  ⟨G,g.block G v ∩ (f.names \ A)⟩

def chosen (g : Net V E D) (p : V → ℚ) (A : Finset V) (y v : V) (f : Claim V E) :=
  argmin (fun u => debit g p (part g p A v f u)) (candidates g A v f).serial y

def side (g : Net V E D) (p : V → ℚ) (A : Finset V) (y v : V) (f : Claim V E) :=
  part g p A v f (chosen g p A y v f)

theorem local_price (hp : ∀ v, 0 ≤ p v) (hf : g.forest f.items)
    (hc : u₀ ∈ candidates g A v f) :
    let e := part g p A v f u₀
    e.items ⊆ f.items ∧ e.names ⊆ f.names \ A ∧
    (∀ z ∈ insert u₀ e.names, g.walk e.items z v) ∧
    ∀ G ⊆ f.items, g.walk G u₀ v →
      debit g p e ≤ net p (g.block G v ∩ (f.names \ A)) (g.bill G) := by
  obtain ⟨hs,hw,he⟩ := through_ok g hf (prize_nn hp (f.names \ A)) (mem_filter.mp hc).2
  refine ⟨hs,inter_subset_right,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact hw
    exact g.in_block.mp (mem_inter.mp h).1
  intro G hG h1
  have h2 := he G hG h1
  rw [net_prize,net_prize] at h2
  exact h2

theorem priced_against (hp : ∀ v, 0 ≤ p v) (hf : g.forest f.items)
    (hu : u₀ ∈ A) (hR : R ⊆ f.names) (hd : Disjoint R A)
    (hr : g.rooted f.items u₀ (insert v R) a) (y : V) :
    debit g p (side g p A y v f) ≤ net p R a := by
  obtain ⟨G,hs,ht,hw⟩ := hr
  have hv := hw v (mem_insert_self _ _)
  have hc : u₀ ∈ candidates g A v f := mem_filter.mpr ⟨hu,g.lift_walk hv hs⟩
  have h1 : R ⊆ g.block G v ∩ (f.names \ A) := by
    intro x hx
    exact mem_inter.mpr ⟨g.in_block.mpr (g.walk_trans
      (g.walk_symm (hw x (mem_insert_of_mem hx))) hv),
      mem_sdiff.mpr ⟨hR hx,disjoint_left.mp hd hx⟩⟩
  have h2 := (minimum (fun z => debit g p (part g p A v f z))
    (candidates g A v f).serial y).2.2 _ (mem_serial.mpr hc)
  refine (h2.trans ((local_price hp hf hc).2.2.2 G hs hv)).trans ?_
  unfold net Δ
  linarith only [value_mono hp h1,ht]

theorem side_ready (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b) (hy : y ∈ A)
    (hf : Ready g N p L y v c f) :
    let e := side g p A y v f
    e.items ⊆ N ∧ e.names ⊆ f.names \ A ∧
    (∃ u ∈ A, ∀ z ∈ insert u e.names, g.walk e.items z v) ∧ debit g p e ≤ c + margin b := by
  have h1 : y ∈ candidates g A v f :=
    mem_filter.mpr ⟨hy,hf.links v (by simp)⟩
  have h2 : chosen g p A y v f ∈ candidates g A v f := by
    rcases (minimum (fun z => debit g p (part g p A v f z))
      (candidates g A v f).serial y).1 with he|he
    · rw [chosen,he];exact h1
    exact mem_serial.mp he
  obtain ⟨h3,h4,h5,_⟩ := local_price hp hf.forest h2
  refine ⟨h3.trans hf.sub,h4,⟨_,(mem_filter.mp h2).1,h5⟩,?_⟩
  have h6 : g.rooted f.items v (insert y f.names) (g.bill f.items) := by
    refine ⟨_,Subset.refl _,le_rfl,?_⟩
    intro z hz
    exact g.walk_trans (g.walk_symm (hf.links v (by simp)))
      (hf.links z (by simp at hz ⊢;tauto))
  have h7 : ∀ z ∈ f.names, p z ≤ b := fun _ h => (le_peak _ (hf.small h)).trans hb
  obtain ⟨u,hu,R,hR,hd,t,h8,h9⟩ := (side_read hp ((peak_nn _ _).trans hb) h7 hy h6).resolve_left hf.quiet
  exact (priced_against hp hf.forest hu hR hd h8 y).trans
    (h9.trans (add_le_add hf.cost le_rfl))
end Desk
end
end R67.Net.Band
