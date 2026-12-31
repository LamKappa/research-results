import RP.SF165.Rate.Graph.Code

namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical

variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V] [Fintype E]
  {G : Ends V E} {v : E → M} {h : E} {S T : Finset V}

def bitN (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

structure Shore (G : Ends V E) (h : E) (S : Finset V) : Prop where
  sub : S ⊆ G.verts
  left : G.a h ∈ S
  right : G.b h ∉ S
  size : (G.cut S).card = 3

def shores (G : Ends V E) (h : E) :=
  G.verts.powerset.filter (Shore G h)

@[simp] theorem mem_shores : S ∈ shores G h ↔ Shore G h S :=
  ⟨fun ht => (mem_filter.mp ht).2,fun ht => mem_filter.mpr ⟨mem_powerset.mpr ht.sub,ht⟩⟩

theorem Shore.through (hs : Shore G h S) : h ∈ G.cut S :=
  G.mem_cut.mpr fun he => hs.right (he.mp hs.left)

theorem Shore.uncross (hs : Shore G h S) (ht : Shore G h T) :
    (G.cut (S \ T)).card + (G.cut (T \ S)).card + 2 ≤ (G.cut S).card+(G.cut T).card := by
  have key (i : E) :
      bitN (i ∈ G.cut (S \ T)) + bitN (i ∈ G.cut (T \ S)) +
      (if i=h then 2 else 0) ≤ bitN (i ∈ G.cut S) + bitN (i ∈ G.cut T) := by
    by_cases h₀ : i=h
    · subst i
      simp [bitN,hs.left,hs.right,ht.left,ht.right]
    by_cases u : G.a i ∈ S <;> by_cases v : G.b i ∈ S <;>
      by_cases a : G.a i ∈ T <;> by_cases b : G.b i ∈ T <;>
      simp [bitN,u,v,a,b,h₀]
  have hc := sum_le_sum (s:=univ) (fun i _ => key i)
  have eq (A : Finset V) : ∑ i, bitN (i ∈ G.cut A) = (G.cut A).card := by
    unfold bitN
    rw [sum_boole,Nat.cast_id]
    simp [Ends.cut]
  simp only [sum_add_distrib,eq,sum_ite_eq',mem_univ,ite_true] at hc
  exact hc

theorem Code.chain (c : Code G v) (hs : Shore G h S) (ht : Shore G h T) :
    S ⊆ T ∨ T ⊆ S := by
  by_contra! no
  obtain ⟨s,h₁,h₂⟩ := not_subset.mp no.1
  obtain ⟨t,h₃,h₄⟩ := not_subset.mp no.2
  have a : 3 ≤ (G.cut (S \ T)).card :=
    c.mincut ⟨s,hs.sub h₁,mem_sdiff.mpr ⟨h₁,h₂⟩⟩
      ⟨G.a h,G.a_mem _,fun h => (mem_sdiff.mp h).2 ht.left⟩
  have b : 3 ≤ (G.cut (T \ S)).card :=
    c.mincut ⟨t,ht.sub h₃,mem_sdiff.mpr ⟨h₃,h₄⟩⟩
      ⟨G.a h,G.a_mem _,fun h => (mem_sdiff.mp h).2 hs.left⟩
  have he := hs.uncross ht
  rw [hs.size,ht.size] at he
  omega

theorem Code.shore_eq (c : Code G v) (hs : Shore G h S) (ht : Shore G h T)
    (eq : G.cut S = G.cut T) : S = T := by
  let A := S \ T ∪ T \ S
  have h0 : G.cut A = ∅ := by
    ext i
    have h' : ¬(G.a i ∈ S ↔ G.b i ∈ S) ↔ ¬(G.a i ∈ T ↔ G.b i ∈ T) := by
      rw [← G.mem_cut,← G.mem_cut,eq]
    simp only [Ends.mem_cut,A,mem_union,mem_sdiff,notMem_empty,iff_false,not_not]
    tauto
  have h1 : G.a h ∉ A := by simp [A,hs.left,ht.left]
  ext x
  by_cases hx : x ∈ G.verts
  · have hu : x ∉ A := fun he => h1 ((c.connected _ h0 _ hx _ (G.a_mem _)).mp he)
    unfold A at hu
    simp only [mem_union,mem_sdiff] at hu
    tauto
  exact iff_of_false (fun he => hx (hs.sub he)) (fun he => hx (ht.sub he))

end
end R65.Rate.Graph
