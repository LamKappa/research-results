import RP.SF85.RouteCache
namespace R85.Parcel.Dispatch
noncomputable section
open Finset ForestDP
open scoped Classical
variable {V I Γ : Type} [DecidableEq V] [DecidableEq Γ] [QCode V] [QCode Γ] [Fintype V] [DecidableEq I] [Fintype Γ]
    {d : Device V I Γ} {x y z v : V} {l o : List Γ}
    {m n : ℕ} {w : Memory Γ m} {U : Finset (List Γ)}


open Device
theorem table_sound (h : l ∈ table d m n x y w) : d.Valid w x y n l := by
  induction n generalizing x y w l with
  | zero => simp only [table_zero,idle_eq] at h; exact vacant_valid h
  | succ n ih =>
    simp only [table_succ] at h
    rcases mem_union.mp (least_mem h) with hv|ho
    · rw [idle_eq] at hv;exact vacant_valid hv
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ho
      split at hi
      next he =>
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
        exact Valid.right he.1 he.2 (ih hs)
      next => contradiction

theorem table_best (h : d.Valid w x y n l) :
    ∃ r ∈ table d m n x y w, d.fee r ≤ d.fee l := by
  induction n generalizing x y w l with
  | zero => simp only [table_zero,idle_eq];exact ⟨l,h.zero,le_rfl⟩
  | succ n ih =>
    simp only [table_succ]
    cases l with
    | nil =>
      obtain ⟨h1,_,_⟩ := h
      cases h1
      exact least_cost d (mem_union_left _ (by rw [idle_eq];exact in_vacant.mpr ⟨rfl,rfl⟩))
    | cons i l =>
      obtain ⟨he,ha,hv⟩ := h.left
      obtain ⟨r,hr,hc⟩ := ih hv
      have h1 : i::r ∈ expand d w x y (table d m n) := by
        refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)
        rw [ite_eq_left (And.intro he ha)]
        exact mem_image_of_mem _ hr
      obtain ⟨s,hs,hq⟩ := least_cost d h1
      refine ⟨s,hs,hq.trans ?_⟩
      simp only [Device.fee,List.map_cons,price_cons] at hc ⊢
      exact add_le_add le_rfl hc


def result (d : Device V I Γ) (m n : ℕ) (x y : V) :=
  ((table d m n x y (fun _ => none)).serial.head?).getD []

theorem retrieve (he : ∃ o, o ∈ d.routes m n x y (fun _ => none)) :
    let l := result d m n x y
    d.Valid (m:=m) (fun _ => none) x y n l ∧ d.fee l = d.table m n x y := by
  obtain ⟨o,ho⟩ := he
  obtain ⟨l,hl,hc⟩ := table_best (Device.correct ho)
  obtain ⟨r,hr,h1⟩ := Device.best (table_sound hl)
  have h2 : r=o := card_le_one.mp (d.routes_one _ _ _ _) _ hr _ ho
  subst r
  let U := table d m n x y (fun _ => none)
  have h3 : U={l} := eq_singleton_iff_unique_mem.mpr
    ⟨hl,fun _ h => card_le_one.mp (table_one _ _ _ _ _) _ h _ hl⟩
  have h4 : result d m n x y=l := by
    change (U.serial.head?).getD []=l
    simp [h3]
  rw [h4,table_eq ho]
  exact ⟨table_sound hl,le_antisymm hc h1⟩

theorem found (m : ℕ) (hn : 1 ≤ n)
    (he : ∃ j, d.src j = x ∧ d.dst j = y) :
    let l := result d m n x y
    d.Valid (m:=m) (fun _ => none) x y n l ∧ d.fee l = d.table m n x y := by
  obtain ⟨j,hx,hy⟩ := he
  have h0 : Path d x y [j] := .leg hx (by rw [hy]; exact .stay _)
  obtain ⟨r,hr,_⟩ := Device.any_clean m h0 (by simp) hn
  exact retrieve ⟨r,hr⟩

theorem table_equals (d : Device V I Γ) (m n : ℕ) (x y : V) :
    d.fee (result d m n x y)=d.table m n x y := by
  by_cases he : (d.routes m n x y (fun _ => none)).Nonempty
  · exact (retrieve he).2
  have hn : (table d m n x y (fun _ => none))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨r,hr,_⟩ := Device.best (table_sound hl)
    exact he ⟨r,hr⟩
  simp [result,hn,Device.table,not_nonempty_iff_eq_empty.mp he,Device.fee]
end
end R85.Parcel.Dispatch

