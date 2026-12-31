import DD.Tree
import DD.Selection

/-! Conditional expectation with physical purchases on the same graph.
Marked vertices are already connected to the root, so their identification in
a group's local subproblem has no extra physical cost. -/
namespace DD
open KSum KSum.Physical Finset Clock
variable {V E I : Type} [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {r : V} {U : Finset V} {J : Finset I}
    {body : I → Finset V} {pay : I → Finset V → Finset E}

/-- The group B buys access for exactly the missing set A. Any terminal
of B outside A may serve as an exit, as may the original root. -/
def Serves (G : Network V E) (r : V) (B A : Finset V) (F : Finset E) :=
  ∀ v ∈ A, ∃ z ∈ insert r (B \ A), Reach G F v z

def bought (pay : I → Finset V → Finset E) : List (I × Finset V) → Finset E
  | [] => ∅
  | t :: l => pay t.1 t.2 ∪ bought pay l

section
variable {c : E → ℝ} {q : I → Finset V → ℝ}

theorem buy_spec (inside : ∀ i ∈ J, body i ⊆ U)
    (hc : ∀ e, 0 ≤ c e)
    (ok : ∀ i ∈ J, ∀ A ⊆ body i, Serves G r (body i) A (pay i A) ∧ bill c (pay i A) ≤ q i A)
    {S : Finset V} {l : List (I × Finset V)}
    (cert : Clock.Order J body S l) :
    bill c (bought pay l) ≤ expense q l ∧
    ∀ P, (∀ u ∈ U, u ∉ S → Reach G P u r) →
      ∀ u ∈ U, Reach G (P ∪ bought pay l) u r := by
  induction cert with
  | done =>
    refine ⟨by simp [bought,expense,bill],fun P ph u hu => ?_⟩
    simpa [bought] using ph u hu (notMem_empty u)
  | @take i A t mi _ _ ih =>
    obtain ⟨valid,fee⟩ := ok i mi (A ∩ body i) inter_subset_right
    refine ⟨?_,?_⟩
    · simp only [bought,expense,List.map_cons,List.sum_cons]
      exact (bill_union_le c _ _ hc).trans (add_le_add fee ih.1)
    · intro P ph u hu
      rw [bought, ← union_assoc]
      refine ih.2 (P ∪ pay i (A ∩ body i)) ?_ u hu
      intro v hv h
      by_cases a : v ∈ A
      · have b : v ∈ body i := by
          by_contra nn
          exact h (mem_sdiff.mpr ⟨a,nn⟩)
        obtain ⟨z,hz,p⟩ := valid v (mem_inter.mpr ⟨a,b⟩)
        refine (reach_mono G subset_union_right p).trans ?_
        rcases mem_insert.mp hz with eq|hz
        · rw [eq]
        · obtain ⟨m,n⟩ := mem_sdiff.mp hz
          exact reach_mono G subset_union_left (ph z (inside i mi m) (fun t => n (mem_inter.mpr ⟨t,m⟩)))
      exact reach_mono G subset_union_left (ph v hv a)

variable [DecidableEq I]
theorem round_spec (idx : List I) {x : I → ℝ}
    (h : Cover idx.toFinset body x U)
    (inside : ∀ i ∈ idx.toFinset, body i ⊆ U)
    (z : ∀ i ∈ idx.toFinset, q i ∅ = 0)
    (hc : ∀ e, 0 ≤ c e)
    (ok : ∀ i ∈ idx.toFinset, ∀ A ⊆ body i,
      Serves G r (body i) A (pay i A) ∧ bill c (pay i A) ≤ q i A)
    (n : ℕ) (enough : U.card ≤ n) :
    let l := Clock.run idx body x q n U
    spans G (bought pay l) (insert r U) ∧
      bill c (bought pay l) ≤ ∑ i ∈ idx.toFinset, x i * value idx.toFinset body x (q i) (body i) ∧
      l.length ≤ n := by
  obtain ⟨cert,len,low⟩ := run_spec idx h z n (Subset.refl _) enough
  obtain ⟨fee,join⟩ := buy_spec inside hc ok cert
  refine ⟨?_, (fee.trans low).trans ?_,len⟩
  · have reach : ∀ a ∈ insert r U, Reach G (bought pay (Clock.run idx body x q n U)) a r := by
      intro a ha
      rcases mem_insert.mp ha with e|u
      · subst a; exact .refl
      simpa only [empty_union] using join ∅ (fun _ hv hn => (hn hv).elim) a u
    exact fun a ha b hb => (reach a ha).trans (reversePath (reach b hb))
  · exact le_of_eq (sum_congr rfl fun i hi => by rw [inter_eq_right.mpr (inside i hi)])

end
end DD
