import RP.SF167.Fan
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A S L B : Finset X} {x y z : X} {K : ℕ} {R : X → X → Prop}


theorem predecessor (f : X → X) (h : S.Nonempty) :
    ∃ x ∈ S,(S.filter fun y => f y=x).card ≤ 1 := by
  apply exists_le_of_sum_le h (f:=fun x => (S.filter fun y => f y=x).card) (g:=fun _ => 1)
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul,mul_one]
  exact card_filter_le ..

theorem leader (S : Finset X) (f : X → X) : Thin S (fun x y => f x=y) := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|h
    · subst S;exact vacuous _
    obtain ⟨x,hx,hp⟩ := predecessor f h
    let C := S.filter fun y => f y=x
    let L := (S.erase x) ∩ insert (f x) C
    have hs : L.card ≤ 2 := (card_le_card inter_subset_right).trans
      ((card_insert_le ..).trans (Nat.add_le_add_right hp 1))
    let p (y : X) := if f y=x then f x else f y
    refine grow (L:=L) hx inter_subset_left (hs.trans (by decide)) ?_ ?_ (ih _ (erase_ssubset hx) p)
    · intro y hy hn he
      refine mem_inter.mpr ⟨mem_erase.mpr ⟨hn,hy⟩,?_⟩
      rcases he with r|r
      · exact mem_insert.mpr (.inl r.symm)
      exact mem_insert_of_mem (mem_filter.mpr ⟨hy,r⟩)
    intro y hy z hz hn he
    rcases he with h|⟨h₁,h₂⟩
    · exact .inl ((ite_eq_right (show f y≠x by rw [h];exact (mem_erase.mp hz).1)).trans h)
    rcases mem_insert.mp (mem_inter.mp h₁).2 with hy'|hy' <;>
      rcases mem_insert.mp (mem_inter.mp h₂).2 with hz'|hz'
    · exact (hn (hy'.trans hz'.symm)).elim
    · exact .inr ((ite_eq_left (mem_filter.mp hz').2).trans hy'.symm)
    · exact .inl ((ite_eq_left (mem_filter.mp hy').2).trans hz'.symm)
    exact (hn (card_le_one.mp hp _ hy' _ hz')).elim

omit [DecidableEq X] in
theorem Thin.weaken (h : Thin S R) {R' : X → X → Prop}
    (hc : ∀ x ∈ S,∀ y ∈ S,x≠y → R' x y → R x y ∨ R y x) :
    Thin S R' := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  intro x hx y hy hn hr
  rcases hc x hx y hy hn hr with h|h
  · exact ha hx hy hn h
  exact (ha hy hx (Ne.symm hn) h).symm
end
end R67.Clusters
