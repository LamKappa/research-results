import RP.SF167.GreedyRank

/-! Auxiliary graphs of real direction classes. Edges retain separate IDs,
including parallel edges and loops. All connectivity statements here
refer to auxiliary potentials, not to additional physical purchases. -/
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical

structure Ends (V E : Type) where
  a : E → V
  b : E → V

variable {V E M : Type} [AddCommGroup M] [Module Bit M]

def flag {I : Type} [DecidableEq I] (S : Finset I) (i : I) : Bit :=
  if i ∈ S then 1 else 0

theorem flag_eq {I : Type} [DecidableEq I] (S : Finset I) (i j : I) :
    flag S i = flag S j ↔ (i ∈ S ↔ j ∈ S) := by
  by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp [flag,a,b]

theorem bits_add (x : M) : x+x = 0 := by
  calc
    _ = x + -x := by rw [binary_neg]
    _ = 0 := add_neg_cancel _

theorem bits_sub (x y : M) : x-y = x+y := by rw [sub_eq_add_neg,binary_neg]

theorem opposite {x y : M} : x+y=0 ↔ x=y :=
  ⟨fun h => (eq_neg_of_add_eq_zero_left h).trans (binary_neg _),by rintro rfl; exact bits_add _⟩

theorem add_self_cancel (x y : M) : x+(x+y)=y := by rw [← add_assoc,bits_add,zero_add]

theorem char_two (x y : Bit) : x+y=y+x := add_comm _ _

namespace Ends
variable [DecidableEq V] [Fintype E] (G : Ends V E)
def verts : Finset V := univ.image G.a ∪ univ.image G.b

theorem a_mem (e : E) : G.a e ∈ G.verts :=
  mem_union_left _ (mem_image_of_mem G.a (mem_univ e))
theorem b_mem (e : E) : G.b e ∈ G.verts :=
  mem_union_right _ (mem_image_of_mem G.b (mem_univ e))

def cut (S : Finset V) : Finset E :=
  univ.filter (fun e => ¬(G.a e ∈ S ↔ G.b e ∈ S))
@[simp] theorem mem_cut {e : E} {S : Finset V} :
    e ∈ G.cut S ↔ ¬(G.a e ∈ S ↔ G.b e ∈ S) := by simp [cut]

theorem outside {e : E} {S : Finset V} :
    e ∉ G.cut S ↔ (G.a e ∈ S ↔ G.b e ∈ S) := by rw [mem_cut,not_not]

theorem cut_eq {S T : Finset V} (h : ∀ i ∈ G.verts, i ∈ S ↔ i ∈ T) :
    G.cut S = G.cut T := by
  ext e
  simp only [mem_cut,h _ (G.a_mem e),h _ (G.b_mem e)]

theorem cut_reduce (S : Finset V) : G.cut (G.verts ∩ S) = G.cut S :=
  G.cut_eq (fun _ hv => by simp [hv])

theorem cut_flip (S : Finset V) : G.cut (G.verts \ S) = G.cut S := by
  ext e
  rw [mem_cut,mem_cut,mem_sdiff,mem_sdiff]
  have a := G.a_mem e
  have b := G.b_mem e
  tauto

theorem cut_flag (S : Finset V) (e : E) [DecidableEq E] :
    flag (G.cut S) e = flag S (G.a e) - flag S (G.b e) := by
  by_cases a : G.a e ∈ S <;> by_cases b : G.b e ∈ S <;>
    simp [flag,a,b,binary_neg]

def Connected := ∀ S : Finset V, G.cut S = ∅ →
  ∀ x ∈ G.verts, ∀ y ∈ G.verts, x ∈ S ↔ y ∈ S

theorem Connected.nonempty {G : Ends V E} (h : G.Connected) {S : Finset V}
    (h₁ : ∃ x ∈ G.verts, x ∈ S) (h₂ : ∃ y ∈ G.verts, y ∉ S) :
    (G.cut S).Nonempty := by
  obtain ⟨x,hx,ha⟩ := h₁
  obtain ⟨y,hy,hb⟩ := h₂
  exact nonempty_iff_ne_empty.mpr fun he => hb ((h _ he x hx y hy).mp ha)

end Ends

structure Code [Fintype E] [DecidableEq V] (G : Ends V E) (v : E → M) : Prop where
  pc : PotentialCode v G.a G.b
  nonzero : ∀ e, v e ≠ 0
  unique : Function.Injective v
  connected : G.Connected

end
end R65.Rate.Graph
