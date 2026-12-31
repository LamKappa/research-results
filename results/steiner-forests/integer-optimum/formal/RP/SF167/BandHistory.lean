import RP.SF167.BandPartition
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {j : V → ℕ} {D₀ k m n : ℕ}


variable [Fintype V]

inductive Tables (g : Net V E D) (N : Finset E) (p : V → ℚ) (k : ℕ) :
    (S : Finset V) → ℕ → Table g N p S → Prop
  | base {d : Table g N p ∅} (first : d.toll = routeCost g N (baseCost g N)) :
      Tables g N p k ∅ 0 d
  | step {L H : Finset V} {n : ℕ} {d : Table g N p L} {u a : Table g N p (L ∪ H)}
      (prior : Tables g N p k L n d) (has_prize : H.Nonempty) (spaced : Spaced p L H k)
      (compute : u.toll = tempCost d H (peak p L) (2*(3*k)+1))
      (close : a.toll = u.closedCost) : Tables g N p k (L ∪ H) (n+1) a

/-- The formula for a large table is a pointwise minimum of the small
table and the shortest-chain closure. -/
theorem fill (g : Net V E D) (N : Finset E) (hp : ∀ v, 0 ≤ p v)
    (h : Stacked p k L n) :
    Hit g N p ∨ ∃ a : Table g N p L, Tables g N p k L n a ∧ a.Covers := by
  induction h with
  | empty =>
    obtain ⟨d,hd,he⟩ := start_table g N p
    exact .inr ⟨d,.base he,hd⟩
  | @append L H n _ hn hs ih =>
    rcases ih with hit|⟨d,history,hd⟩
    · exact .inl hit
    rcases temporary hp (le_refl (peak p L)) hs.disj d (2*(3*k)+1) with hit|⟨u,hu⟩
    · exact .inl hit
    have hf : u.Short k := by
      intro x y S c h1 h2 h3
      rw [hu]
      exact small_case hp hs hd h1 h2 h3
    rcases finish_band hp u with hit|⟨a,ha⟩
    · exact .inl hit
    refine .inr ⟨a,.step history hn hs hu ha,?_⟩
    intro x y R c hr h
    obtain ⟨z,hz,h0⟩ := h.code
    have h1 := two_ports hs hf h0 (subset_insert y R) hr (mem_insert_self _ _)
    rw [ha]
    exact (final_chain hs hf h1 hr hp).trans (by unfold reduced; linarith only [hz])

def keep (S : Finset V) (j : V → ℕ) (m : ℕ) := S.filter fun v => j v % shifts ≠ m
def under (p : V → ℚ) (v : V) := univ.filter fun w => 0 < p w ∧ p w ≤ p v

def Checked (g : Net V E D) (N : Finset E) (p : V → ℚ) (k : ℕ) (L : Finset V) :=
  ∃ n ≤ L.card, ∃ a : Table g N p L, Tables g N p k L n a ∧ a.Covers
def Covered (g : Net V E D) (N : Finset E) (p : V → ℚ) (k : ℕ) :=
  ∀ v : V, ∃ j, Scale p (under p v) j ∧ (∀ x ∈ under p v, j x < (under p v).card) ∧
    ∀ m < shifts, Checked g N p k (keep (under p v) j m)

theorem check_prices (g : Net V E D) (N : Finset E) (hp : ∀ v, 0 ≤ p v)
    (h0 : Enough shifts k) : Hit g N p ∨ Covered g N p k := by
  unfold Covered
  apply checkAll
  intro v
  have hpos (w : V) (hw : w ∈ under p v) : 0 < p w := (mem_filter.mp hw).2.1
  obtain ⟨j,hs,hb,_⟩ := scales hpos
  have one (m : Fin shifts) : Hit g N p ∨ Checked g N p k (keep (under p v) j m.val) := by
    let A := keep (under p v) j m.val
    have he : A ⊆ under p v := filter_subset _ _
    have hn (x) (hx : x ∈ A) : j x % shifts ≠ m.val := (mem_filter.mp hx).2
    have hfar : Far p ∅ A := ⟨disjoint_empty_left _,by simp⟩
    obtain ⟨n,h⟩ := stack_extend h0 (hs.sub he) m.isLt hn .empty hfar
    rw [empty_union] at h
    exact (fill g N hp h).imp_right (fun ha => ⟨n,h.bound,ha⟩)
  rcases checkAll one with hit|h
  · exact .inl hit
  · exact .inr ⟨j,hs,hb,fun m hm => h ⟨m,hm⟩⟩

end Band
end
end R67.Net
