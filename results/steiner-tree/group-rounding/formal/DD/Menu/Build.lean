import DD.Group
/-! Fixed-rank buy menu. Enumerate unions of a bounded number of
shortest routes. No enumeration of the graph's full edge powerset. -/
namespace DD.Menu
open KSum Physical Normalize Finset
variable {V E : Type} [DecidableEq E]

def choices (L : List (Finset E)) : ℕ → List (Finset E)
  | 0 => [∅]
  | n+1 => choices L n ++ L.flatMap fun Q => (choices L n).map (fun H => Q ∪ H)

variable {L : List (Finset E)} {n m : ℕ} {A B : Finset E}

theorem extend (a : A ∈ choices L n) : A ∈ choices L (n+1) := by
  rw [choices]; exact List.mem_append_left _ a

theorem promote (a : A ∈ choices L n) (le : n ≤ m) : A ∈ choices L m := by
  induction le with
  | refl => exact a
  | step _ h => exact extend h

theorem add (l : A ∈ L) (r : B ∈ choices L n) : A ∪ B ∈ choices L (n+1) := by
  rw [choices]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,l,List.mem_map.mpr ⟨_,r,rfl⟩⟩)

theorem union (l : A ∈ choices L n) (r : B ∈ choices L m) : A ∪ B ∈ choices L (n+m) := by
  induction n generalizing A with
  | zero =>
    have e : A = ∅ := by simpa [choices] using l
    simpa [e] using r
  | succ k ih =>
    rw [Nat.succ_add]
    rw [choices] at l
    rcases List.mem_append.mp l with p|p
    · exact extend (ih p)
    obtain ⟨C,hc,q⟩ := List.mem_flatMap.mp p
    obtain ⟨F,hf,rfl⟩ := List.mem_map.mp q
    rw [Finset.union_assoc]
    exact add hc (ih hf)

theorem zero : (∅ : Finset E) ∈ choices L 0 := by simp [choices]

variable {G : Network V E} {c : E → ℝ}
def Covers (G : Network V E) (c : E → ℝ) (L : List (Finset E)) :=
  ∀ u v a, Route G c u v a → ∃ F ∈ L, Reach G F u v ∧ bill c F ≤ a

theorem branch (h : Covers G c L) (nn : ∀ i, 0 ≤ c i)
    (t : BTree V) (rt : t.Routed (Route G c)) :
    ∃ F ∈ choices L (2*t.labels.length - 2), bill c F ≤ t.cost ∧
      ∀ u ∈ t.labels, Reach G F t.root u := by
  induction t with
  | tip v =>
    refine ⟨∅,by simp [BTree.labels,choices],by simp [bill,BTree.cost],?_⟩
    intro u hu; have e : u = v := by simpa [BTree.labels] using hu
    subst u; exact .refl
  | fork v i a j b il ir =>
    obtain ⟨ri,al,rj,br⟩ := rt
    obtain ⟨A,ma,ca,pa⟩ := il ri
    obtain ⟨B,mb,cb,pb⟩ := ir rj
    obtain ⟨P,mp,hp,cp⟩ := h _ _ _ al
    obtain ⟨Q,mq,hq,cq⟩ := h _ _ _ br
    have lenL := List.length_pos_of_mem i.rep_mem
    have lenR := List.length_pos_of_mem j.rep_mem
    refine ⟨(P ∪ A) ∪ (Q ∪ B),?_,?_,?_⟩
    · apply promote (union (add mp ma) (add mq mb))
      rw [BTree.labels,List.length_append];omega
    · rw [BTree.cost]
      linarith only [bill_union_le c (P ∪ A) (Q ∪ B) nn, bill_union_le c P A nn,
        bill_union_le c Q B nn,ca,cb,cp,cq]
    intro z hz
    rw [BTree.labels,List.mem_append] at hz
    rcases hz with m|m
    · exact reach_mono G subset_union_left ((reach_mono G subset_union_left hp).trans
        (reach_mono G subset_union_right (pa z m)))
    · exact reach_mono G subset_union_right ((reach_mono G subset_union_left hq).trans
        (reach_mono G subset_union_right (pb z m)))

variable [DecidableEq V]
theorem bundle (h : Covers G c L) (nn : ∀ i, 0 ≤ c i)
    {T : Finset V} {r : V} (ne : T.Nonempty) (old : spans G A (insert r T)) :
    ∃ F ∈ choices L (2*T.card), bill c F ≤ bill c A ∧ ∀ u ∈ T, Reach G F u r := by
  obtain ⟨t,w,_,_,a,b,le,nd,eq⟩ := normalize nn ne old
  obtain ⟨P,mp,hp,cp⟩ := h _ _ _ a
  obtain ⟨Q,mq,cq,hq⟩ := branch h nn t b
  have len : t.labels.length = T.card := by
    rw [←eq,Twig.labels,List.toFinset_card_of_nodup nd]
  have ln := List.length_pos_of_mem t.rep_mem
  refine ⟨P ∪ Q,promote (add mp mq) (by omega),?_,?_⟩
  · linarith only [bill_union_le c P Q nn,cp,cq,le]
  · intro u hu
    have m : u ∈ t.labels := List.mem_toFinset.mp (show u ∈ Twig.labels t from eq.symm ▸ hu)
    exact reversePath ((reach_mono G subset_union_left hp).trans
      (reach_mono G subset_union_right (hq u m)))

end DD.Menu
