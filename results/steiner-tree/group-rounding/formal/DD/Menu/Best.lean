import DD.Menu.Components

namespace DD.Menu
open KSum Physical Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {w : E → ℚ} {vs : List V} {es : List E}
    {A M B : Finset V} {r : V} {k : ℕ}

/-- The search uses the given order of physical edges for all labels.
No enumeration of sets outside the group size bound is used. -/
def accepts (G : Network V E) (vs : List V) (es : List E) (r : V) (B A : Finset V)
    (F : Finset E) : Bool :=
  let tab := Partition.labels G (es.filter fun i => decide (i ∈ F))
  vs.all fun u => !decide (u ∈ A) ||
    vs.any fun v => decide (v ∈ insert r (B \ A)) && decide (tab u = tab v)

theorem filter_all (full : ∀ e, e ∈ es) (F : Finset E) :
    (es.filter fun i => decide (i ∈ F)).toFinset = F := by
  ext; simp [full]

theorem test_correct (ve : ∀ v, v ∈ vs) (ee : ∀ e, e ∈ es) (F : Finset E) :
    accepts G vs es r B A F ↔ Serves G r B A F := by
  simp only [accepts,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Partition.labels_iff,filter_all ee]
  constructor
  · intro h u hu
    obtain ⟨v,_,mv,path⟩ := (h u (ve u)).resolve_left (fun e => e hu)
    exact ⟨v,mv,path⟩
  · intro h u _
    by_cases hu : u ∈ A
    · obtain ⟨v,mv,path⟩ := h u hu
      exact .inr ⟨v,ve v,mv,path⟩
    exact .inl hu

def tally (w : E → ℚ) (F : Finset E) : ℚ := ∑ e ∈ F, w e

def offer (G : Network V E) (w : E → ℚ) (vs : List V) (es : List E) (r : V)
    (k : ℕ) (B A : Finset V) : Finset E :=
  let pool := (choices (menu G w vs es) (2*k)).filter (accepts G vs es r B A)
  (pool.argmin (tally w)).getD ∅

theorem offer_ok (ve : ∀ v, v ∈ vs) (ee : ∀ e, e ∈ es) (hw : ∀ e, 0 ≤ w e)
    (rank : A.card ≤ k) (feas : ∃ P, Serves G r B A P) :
    BestBuy G r (fun e => (w e:ℝ)) B A (offer G w vs es r k B A) := by
  let pool := (choices (menu G w vs es) (2*k)).filter (accepts G vs es r B A)
  have candidate (P : Finset E) (h : Serves G r B A P) :
      ∃ C ∈ pool, bill (fun e => (w e:ℝ)) C ≤ bill (fun e => (w e:ℝ)) P := by
    obtain ⟨C,m,cost,s⟩ :=
      cover_all (menu_covers ve ee hw) (fun i => by exact_mod_cast hw i) h
    exact ⟨C,List.mem_filter.mpr ⟨promote m (by omega),(test_correct ve ee C).mpr s⟩,cost⟩
  obtain ⟨P,hP⟩ := feas
  obtain ⟨C,hC,_⟩ := candidate _ hP
  change BestBuy _ _ _ _ _ ((pool.argmin (tally w)).getD ∅)
  cases h : List.argmin (tally w) pool with
  | none => exact (List.ne_nil_of_mem hC (List.argmin_eq_none.mp h)).elim
  | some a =>
    change BestBuy _ _ _ _ _ a
    have m := List.argmin_mem h
    refine ⟨(test_correct ve ee a).mp (List.mem_filter.mp m).2,?_⟩
    intro F hf
    obtain ⟨D,hD,bd⟩ := candidate F hf
    have e := (List.argmin_eq_some_iff.mp h).2.1 _ hD
    have le : (tally w a:ℝ) ≤ tally w D := Rat.cast_le.mpr e
    simp only [tally,Rat.cast_sum] at le
    exact le.trans bd

theorem offer_feasible (ve : ∀ v, v ∈ vs) (ee : ∀ e, e ∈ es) (hw : ∀ e, 0 ≤ w e)
    (rank : B.card ≤ k) (sub : A ⊆ B) (inc : B ⊆ M)
    {F : Finset E} (sp : spans G F (insert r M)) :
    BestBuy G r (fun e => (w e:ℝ)) B A (offer G w vs es r k B A) :=
  offer_ok ve ee hw (le_trans (card_le_card sub) rank)
    ⟨F,fun v h => ⟨r,mem_insert_self ..,
      sp v (mem_insert_of_mem (inc (sub h))) _ (mem_insert_self ..)⟩⟩
end DD.Menu
