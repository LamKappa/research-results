import RP.SF165.Rate.Graph.Linear
import RP.SF165.Rate.Graph.Code
import RP.SF165.Rate.Graph.Source
import RP.SF165.Rate.Graph.Odd

namespace R65.Rate.Graph
open R67 R67.Guard Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V] [Fintype E]
  {G : Ends V E} {v : E → M}

theorem Code.even_read (c : Code G v) {u : E → Bit} (he : G.Even u) :
    ∃ f : M →ₗ[Bit] Bit, ∀ i, f (v i) = u i := by
  apply lift_values v u
  intro a ha
  obtain ⟨t,ht⟩ := c.pc.backward a (LinearMap.mem_ker.mpr ha)
  let S := G.verts.filter fun x => t x ≠ 0
  have h (x) (hx : x ∈ G.verts) : flag S x = t x := by
    rcases bit_cases (t x) with hl|hl <;> simp [flag,S,hx,hl]
  have eq : a = flag (G.cut S) := by
    funext i
    rw [ht i,G.cut_flag,h _ (G.a_mem _),h _ (G.b_mem _)]
  rw [eq,combine_flag]
  exact he S

theorem Code.read_even (c : Code G v) (f : M →ₗ[Bit] Bit) :
    G.Even (fun i => f (v i)) := by
  intro S
  unfold Ends.parity
  rw [← map_sum,c.zero,map_zero]

section
variable {D : Type} [DecidableEq D] [Fintype D]

def names (R : Finset D) (f : Mask D →ₗ[Bit] Bit) : Mask D :=
  fun d => f (clip R (single d))

omit [Fintype D] in
theorem names_off (R : Finset D) (f : Mask D →ₗ[Bit] Bit) {d : D} (hd : d ∉ R) :
    names R f d = 0 := by
  have h : clip R (single d) = 0 := by
    funext x
    by_cases he : x=d
    · subst x; simp [clip,hd]
    simp [clip,single,he]
  rw [names,h,map_zero]

theorem names_eq (R : Finset D) (f : Mask D →ₗ[Bit] Bit) (v : Mask D) :
    pair v (names R f) = f (clip R v) := by
  have he := congrArg (fun x => f (clip R x)) (expand v)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact he

omit [Fintype E] in
theorem Code.named {A : Finset E} {R : Finset D} {s : E → Mask D} {H : Ends V ↥A}
    (c : Code H (labels R s A)) {u : ↥A → Bit} (hu : H.Even u) :
    ∃ m : Mask D, (∀ i, pair (s i.val) m = u i) ∧ (∀ d ∉ R, m d = 0) := by
  obtain ⟨f,hf⟩ := c.even_read hu
  exact ⟨names R f,fun i => (names_eq R f _).trans (hf i),fun _ hd => names_off R f hd⟩

end
end
end R65.Rate.Graph
