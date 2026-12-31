import DD.LLP.Repair
import DD.LLP.Minimize

namespace DD.LLP
open Finset Clock
variable {I V K : Type} [DecidableEq V] [DecidableEq I]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def hit (G : I → Finset V) (B : Finset V) (i : I) : K :=
  if Disjoint B (G i) then 0 else 1

def both (G : I → Finset V) (B : Finset V) (i : I) : K :=
  hit G B i + if B ⊆ G i then 1 else 0

/-- All rows indexed by explicit input lists. There is no scan over an
unbounded power set followed by a rejection test. -/
def table (G : I → Finset V) (L : List V) (M : List I) : List ((I → K) × K) :=
  (L.map fun v => (hit G {v},1)) ++
  (L.map fun v => ((fun i => -hit G {v} i),-1)) ++
  (M.map fun i => (both G (G i),2))

variable {J : Finset I} {G : I → Finset V} {k : ℕ} {L : List V} {M : List I}
    {x : I → K} {single : V → I} {ε : K}

omit [DecidableEq I] [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_hit (J : Finset I) (G : I → Finset V) (B : Finset V) (x : I → K) :
    dot J (hit G B) x = mu J G x B :=
  sum_congr rfl fun i _ => by unfold hit; split <;> simp

omit [DecidableEq I] [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_both (J : Finset I) (G : I → Finset V) (B : Finset V) (x : I → K) :
    dot J (both G B) x = mu J G x B + sigma J G x B := by
  unfold dot mu sigma
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hm : Disjoint B (G i) <;> by_cases h : B ⊆ G i <;> simp [both,hit,hm,h,add_mul]

omit [DecidableEq I] in
theorem tame_rows {r : (I → K) × K} (h : r ∈ table G L M) : tame J r.1 := by
  simp only [table,List.mem_append,List.mem_map] at h
  intro i _
  rcases h with (⟨v,_,rfl⟩|⟨v,_,rfl⟩)|⟨j,_,rfl⟩
  · simp only [hit]; split <;> norm_num
  · simp only [hit]; split <;> norm_num
  · simp only [both,hit]; split_ifs <;> norm_num

structure Complete (G : I → Finset V) (L : List V) (M : List I) (k : ℕ)
    (single : V → I) : Prop extends Model M.toFinset G L.toFinset k single where
  present : ∀ B ⊆ L.toFinset, B.Nonempty → B.card ≤ k → ∃ i ∈ M, G i = B
  nonempty : ∀ i ∈ M, (G i).Nonempty

omit [IsStrictOrderedRing K] in
theorem complete_fits (m : Complete G L M k single) (h : Valid M.toFinset G x L.toFinset k) :
    fits M.toFinset (table G L M) 0 x := by
  intro r hr
  simp only [table,List.mem_append,List.mem_map] at hr
  rcases hr with (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)|⟨j,hj,rfl⟩
  · simp [dot_hit,h.full v (List.mem_toFinset.mpr hv)]
  · simp only [dot_neg,dot_hit,h.full v (List.mem_toFinset.mpr hv),add_zero,le_refl]
  · have a := List.mem_toFinset.mpr hj
    simpa only [dot_both,add_zero] using h.rows (G j) (m.contained j a)
      (m.nonempty j hj) (m.size j a)

theorem complete_approx (m : Complete G L M k single)
    (h : fits M.toFinset (table G L M) ε x) (nn : ∀ i ∈ M.toFinset, 0 ≤ x i) :
    Approx M.toFinset G x L.toFinset k ε := by
  refine ⟨nn,?_,?_,?_⟩
  · intro v hv
    have z := h (hit G {v},1) (by
      simp only [table,List.mem_append,List.mem_map]
      exact Or.inl (Or.inl ⟨v,List.mem_toFinset.mp hv,rfl⟩))
    simp only [dot_hit] at z
    linarith
  · intro v hv
    have z := h ((fun i => -hit G {v} i),-1) (by
      simp only [table,List.mem_append,List.mem_map]
      exact Or.inl (Or.inr ⟨v,List.mem_toFinset.mp hv,rfl⟩))
    simp only [dot_neg,dot_hit] at z
    linarith
  · intro B sub big r
    obtain ⟨j,hj,eq⟩ := m.present B sub (card_pos.mp (by omega)) r
    have z := h (both G (G j),2) (by
      simp only [table,List.mem_append,List.mem_map]
      exact Or.inr ⟨j,hj,rfl⟩)
    simp only [dot_both,eq] at z
    linarith

theorem valid_box (m : Complete G L M k single) (h : Valid M.toFinset G x L.toFinset k)
    (i : I) (hi : i ∈ M.toFinset) : 0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨v,hv⟩ := m.nonempty _ (List.mem_toFinset.mp hi)
  refine ⟨h.nonneg _ hi,?_⟩
  rw [← h.full v (m.contained i hi hv)]
  unfold mu
  have e : x i = (if Disjoint ({v} : Finset V) (G i) then 0 else x i) := by simp [hv]
  exact le_trans e.le (single_le_sum (f:=fun j => if Disjoint ({v} : Finset V) (G j) then 0 else x j)
    (fun j hj => by split;exact le_rfl;exact h.nonneg j hj) hi)
end DD.LLP
