import DD.Scale.Quotient
import DD.Tree
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]

def label (G : Network V E) (es : List E) (F : Finset E) :=
  Partition.labels G (es.filter fun i => decide (i ∈ F))

def spansTest (G : Network V E) (es : List E) (T : List V) (F : Finset E) : Bool :=
  T.all fun u => T.all fun v => decide (label G es F u = label G es F v)

def improve (G : Network V E) (es : List E) (T : List V) (F : Finset E) (i : E) :=
  if spansTest G es T (F.erase i) then F.erase i else F

def polish (G : Network V E) (es : List E) (T : List V) (F : Finset E) :=
  es.foldl (improve G es T) F

variable {G : Network V E} {es : List E} {T : List V} {F P : Finset E} {c : E → ℝ}

theorem test (q : ∀ i, i ∈ es) (G : Network V E) (T : List V) (F : Finset E) :
    spansTest G es T F ↔ spans G F T.toFinset := by
  simp only [spansTest,List.all_eq_true,spans,List.mem_toFinset]
  have ok (x y) : label G es F x = label G es F y ↔ Reach G F x y := by
    rw [label,Partition.labels_iff,solid q]
  exact ⟨fun h x u y v => (ok x y).mp (of_decide_eq_true (h x u y v)),
    fun h x u y v => decide_eq_true ((ok x y).mpr (h x u y v))⟩

theorem possible (q : ∀ i, i ∈ es) :
    spansTest G es T es.toFinset ↔ ∃ F, spans G F T.toFinset := by
  rw [test q]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨P,u⟩ x m y n
    exact reach_mono _ (fun i _ => List.mem_toFinset.mpr (q i)) (u x m y n)

omit [DecidableEq V] in
theorem larger {K : Finset V} (p : spans G F K) (q : F ⊆ P) : spans G P K :=
  fun _ h _ t => reach_mono _ q (p _ h _ t)

theorem pruneAux (q : ∀ i, i ∈ es) (h : spans G F T.toFinset) (L : List E) :
    let result := L.foldl (improve G es T) F
    result ⊆ F ∧ spans G result T.toFinset ∧
      ∀ P ⊆ result, spans G P T.toFinset → ∀ i ∈ L, i ∈ result → i ∈ P := by
  induction L generalizing F with
  | nil => exact ⟨Subset.refl _,h,by simp⟩
  | cons i L ih =>
    let Q := improve G es T F i
    have y : Q ⊆ F ∧ spans G Q T.toFinset ∧
        ∀ P ⊆ Q, spans G P T.toFinset → i ∈ Q → i ∈ P := by
      unfold Q improve
      split
      · rename_i g
        exact ⟨erase_subset _ _,(test q ..).mp g,fun _ _ _ ti => (notMem_erase _ _ ti).elim⟩
      · rename_i g
        refine ⟨Subset.refl _,h,?_⟩
        intro P k s _
        by_contra v
        have u : P ⊆ F.erase i := fun j m =>
          mem_erase.mpr ⟨fun e => v (e ▸ m),k m⟩
        exact g ((test q ..).mpr (larger s u))
    obtain ⟨w,n,k⟩ := ih y.2.1
    refine ⟨w.trans y.1,n,?_⟩
    intro P p v j hj m
    rcases List.mem_cons.mp hj with e|e
    · subst j
      exact y.2.2 P (p.trans w) v (w m)
    exact k _ p v _ e m

theorem polished (q : ∀ i, i ∈ es) (h : spans G F T.toFinset) :
    polish G es T F ⊆ F ∧ Tree G T.toFinset (polish G es T F) := by
  obtain ⟨w,n,k⟩ := pruneAux q h es
  obtain ⟨Q,z,g⟩ := prune_tree n
  have eq : polish G es T F = Q := Subset.antisymm (fun i e => k Q z g.1 i (q i) e) z
  exact ⟨w,eq.symm ▸ g⟩
end
end DD.Scale
