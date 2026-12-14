import ST.Slide
/-! Second round of the simultaneous exchange.
A single retained ID, previously joining z,u, now represents either
y,z (the old A) or y,u.  Choice can be deferred until the current
tree is known.  There is no condition on the exterior in this round. -/
namespace ST
open KSum Physical
variable {V I : Type} [DecidableEq I] {G H : Network V I} {F : Finset I}

def Agrees (G H : Network V I) (F : Finset I) : Prop :=
  ∀ i ∈ F, G.ends i = H.ends i

theorem Agrees.reach (a : Agrees G H F) {x y} (h : Reach G F x y) :
    Reach H F x y := by
  refine lift_witness_reach H G ?_ h
  intro i hi
  rw [a i hi]
  exact step hi

theorem Agrees.forest (a : Agrees G H F) (h : Forest G F) : Forest H F := by
  intro i hi r
  rw [←a i hi] at r
  have p : Agrees H G (F.erase i) := fun j hj => (a j (Finset.mem_of_mem_erase hj)).symm
  exact h i hi (p.reach r)

def change (G : Network V I) (i : I) (z : V × V) : Network V I :=
  ⟨fun j => if j = i then z else G.ends j⟩

@[simp] theorem change_self (G : Network V I) (i) (z) : (change G i z).ends i = z := by
  simp [change]

theorem change_else (G : Network V I) (i) (z) {j} (e : j ≠ i) :
    (change G i z).ends j = G.ends j := ite_eq_right e

theorem replace_link (h : Forest G F) {i} (hi : i ∈ F) {x y : V}
    (sep : ¬ Reach G (F.erase i) x y) : Forest (change G i (x,y)) F := by
  have p : Agrees (change G i (x,y)) G (F.erase i) :=
    fun _ hj => change_else _ _ _ (Finset.mem_erase.mp hj).1
  have q : Agrees G (change G i (x,y)) (F.erase i) := fun _ hj => (p _ hj).symm
  rw [←Finset.insert_erase hi,forest_insert_iff _ (Finset.notMem_erase i F),change_self]
  exact ⟨q.forest (h.mono G (Finset.erase_subset ..)),fun r => sep (p.reach r)⟩

theorem pivot_link (h : Forest G F) {i} (hi : i ∈ F) (y : V) :
    Forest (change G i (y,(G.ends i).1)) F ∨ Forest (change G i (y,(G.ends i).2)) F := by
  by_cases s : Reach G (F.erase i) y (G.ends i).1
  · exact .inr (replace_link h hi fun r => h i hi ((rev s).trans r))
  exact .inl (replace_link h hi s)

def Pivot (G H : Network V I) (A : Finset I) (y : I → V) : Prop :=
  (∀ i ∈ A, H.ends i = (y i,(G.ends i).1) ∨ H.ends i = (y i,(G.ends i).2)) ∧
  ∀ i ∉ A, H.ends i = G.ends i

/-- All requested A-only pivots can be performed. The result is still
a forest on the same set of IDs, even if target vertices coincide. -/
theorem pivot_many (h : Forest G F) (A : Finset I) (sub : A ⊆ F) (y : I → V) :
    ∃ H, Forest H F ∧ Pivot G H A y := by
  induction A using Finset.induction_on with
  | empty => exact ⟨G,h,by simp [Pivot]⟩
  | @insert i A out ih =>
    obtain ⟨H,f,inA,elseA⟩ := ih ((Finset.subset_insert ..).trans sub)
    have hi := sub (Finset.mem_insert_self i A)
    have step (z) (hz : Forest (change H i z) F)
        (ez : z = (y i,(H.ends i).1) ∨ z = (y i,(H.ends i).2)) :
        ∃ K, Forest K F ∧ Pivot G K (insert i A) y := by
      refine ⟨_,hz,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | ha
        · rw [change_self,←elseA _ out]
          exact ez
        rw [change_else H i z (j:=j) (fun eq => out (eq ▸ ha))]
        exact inA _ ha
      intro j hj
      rw [Finset.mem_insert,not_or] at hj
      rw [change_else _ _ _ hj.1]
      exact elseA _ hj.2
    rcases pivot_link f hi (y i) with p|p
    · exact step _ p (.inl rfl)
    exact step _ p (.inr rfl)

theorem Pivot.ends (p : Pivot G H A y) {T} (en : internal G F T)
    (ht : ∀ i ∈ A, y i ∈ T) : internal H F T := by
  intro i hi
  by_cases t : i ∈ A
  · rcases p.1 _ t with e|e <;> rw [e]
    · exact ⟨ht _ t,(en i hi).1⟩
    exact ⟨ht _ t,(en i hi).2⟩
  rw [p.2 _ t]
  exact en i hi
end ST
