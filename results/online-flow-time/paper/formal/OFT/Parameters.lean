module

public import OFT.Upper

/-! Actual per-instance parameters. For an empty instance both
parameters default to zero. The rule does not take them as inputs. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

def rho (g : Gaps) : ℝ :=
  g.inits.toFinset.sup' (show g.inits.toFinset.Nonempty from
    ⟨[],List.mem_toFinset.mpr ((List.mem_inits ..).mpr List.nil_prefix)⟩)
    (fun u => u.sum / MaxGap u)

theorem rho_ge {u g : Gaps} (h : u <+: g) : u.sum / MaxGap u ≤ rho g :=
  le_sup' (fun t : Gaps => t.sum / MaxGap t)
    (List.mem_toFinset.mpr ((List.mem_inits ..).mpr h))

theorem rho_nn (g : Gaps) : 0 ≤ rho g := by simpa using rho_ge (List.nil_prefix : ([]:Gaps) <+: g)

theorem rho_iff {g : Gaps} (hg : Positive g) {L : ℝ} (hn : 0 ≤ L) :
    rho g ≤ L ↔ PrefixBound g L := by
  constructor
  · rintro h u v rfl
    by_cases e : u = []
    · simp [e]
    exact (div_le_iff₀ (maxGap_pos hg.of_append e)).mp
      ((rho_ge (List.prefix_append u v)).trans h)
  · intro h
    apply (sup'_le_iff ..).mpr
    intro u hu
    obtain ⟨v,rfl⟩ := (List.mem_inits ..).mp (List.mem_toFinset.mp hu)
    by_cases e : u = []
    · simpa [e] using hn
    exact (div_le_iff₀ (maxGap_pos hg.of_append e)).mpr (h _ _ rfl)

theorem rho_one {g : Gaps} (hg : Positive g) (hn : g ≠ []) : 1 ≤ rho g := by
  cases g with
  | nil => contradiction
  | cons a u =>
    have ha := (Positive.cons_iff.mp hg).1
    simpa [max_eq_left ha.le,ha.ne'] using rho_ge (List.prefix_append [a] u)

def maxChunk (g : Gaps) := g.inits.toFinset.sup (fun u => tally g (grade u))

theorem chunk_iff {g : Gaps} {n : ℕ} : maxChunk g ≤ n ↔ ChunkBound g n := by
  rw [maxChunk,Finset.sup_le_iff]
  constructor
  · intro h k
    by_cases he : ∃ u ∈ g.inits, grade u = k
    · obtain ⟨u,hu,rfl⟩ := he
      exact h _ (List.mem_toFinset.mpr hu)
    · have hh : g.inits.filter (fun u => decide (u ≠ [] ∧ grade u = k)) = [] := by
        by_contra hn
        obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨h1,h2⟩ := List.mem_filter.mp hu
        exact he ⟨_,h1,(of_decide_eq_true h2).2⟩
      rw [tally,hh,List.length_nil];exact Nat.zero_le _
  · exact fun h u _ => h (grade u)

theorem chunk_one {g : Gaps} (hn : g ≠ []) : 1 ≤ maxChunk g := by
  have h := (chunk_iff (g:=g)).mp (le_refl (maxChunk g)) (grade g)
  induction g using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u a _ =>
    rw [tally_last,ite_eq_left rfl] at h;omega

theorem chunk_le_len (g : Gaps) : maxChunk g ≤ g.length := by
  rw [chunk_iff]
  intro k
  induction g using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    rw [tally_last,List.length_append,List.length_singleton]
    split <;> omega

namespace Instance
variable {ι : Type} [Fintype ι]

def rhoI (I : Instance ι) : ℝ :=
  (insert 0 (univ.image fun i => rho (I.g i))).max' (insert_nonempty ..)

def m₂ (I : Instance ι) := univ.sup (fun i => maxChunk (I.g i))

theorem rhoI_nn (I : Instance ι) : 0 ≤ I.rhoI := le_max' _ _ (mem_insert_self ..)

theorem prefixes (I : Instance ι) (i : ι) : PrefixBound (I.g i) I.rhoI :=
  (rho_iff (I.pos i) I.rhoI_nn).mp (le_max' _ _ (mem_insert_of_mem
    (mem_image_of_mem (fun j => rho (I.g j)) (mem_univ i))))

theorem chunks (I : Instance ι) (i : ι) : ChunkBound (I.g i) I.m₂ :=
  chunk_iff.mp (le_sup (f:=fun j => maxChunk (I.g j)) (mem_univ i))

theorem m₂_pos (I : Instance ι) (i : ι) : 1 ≤ I.m₂ :=
  (chunk_one (I.ne i)).trans (chunk_iff.mpr (I.chunks i))

def Lambda (I : Instance ι) := min I.rhoI (2*(I.m₂:ℝ))

end Instance
end OFT
