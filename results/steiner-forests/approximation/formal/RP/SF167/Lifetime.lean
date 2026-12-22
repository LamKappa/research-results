import RP.SF167.Tails
/-! A lifetime read directly from the uncontracted, named history. -/
namespace R67.Net
open Finset Module Submodule
noncomputable section
open scoped Classical

variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A : Finset R} {h : History E} {w : E → ℚ}

/-- Waiting time until the two vertices are in the same old block. -/
def untilJoined (g : Net V E D) : History E → Finset E → V → V → ℚ
  | .done,_,_,_ => 0
  | .tick e t tail,P,x,y => (if g.walk P x y then 0 else t) +
    untilJoined g tail (insert e P) x y

def crossesFor (g : Net V E D) (d : D) (z : Stamp V) : ℚ :=
  if g.sig z.cut d ≠ 0 then z.len else 0

theorem named_blocks (g : Net V E D) (P : Finset E) (d : D) :
    (g.active P).filter (fun S => g.sig (tag S) d ≠ 0) =
    if g.walk P (g.ask d).1 (g.ask d).2 then ∅ else
      {g.block P (g.ask d).1,g.block P (g.ask d).2} := by
  let x := (g.ask d).1
  let y := (g.ask d).2
  by_cases he : g.walk P x y
  · rw [ite_eq_left he]
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨ha,hne⟩ := mem_filter.mp hs
    exact hne (sub_eq_zero.mpr (g.walk_const he (g.active_closed ha)))
  rw [ite_eq_right he]
  have hne : g.block P x ≠ g.block P y := mt g.block_eq.mp he
  have hx : g.sig (tag (g.block P x)) d ≠ 0 := by
    unfold sig
    change tag _ x - tag _ y ≠ 0
    simp [tag,g.eq_of_in_part (g.mem_parts P x),hne]
  have hy : g.sig (tag (g.block P y)) d ≠ 0 := by
    unfold sig
    change tag _ x - tag _ y ≠ 0
    simp [tag,g.eq_of_in_part (g.mem_parts P y),Ne.symm hne]
  ext S
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨ha,hs⟩
    have hS := (mem_filter.mp ha).1
    by_contra! hn
    apply hs
    simp [sig,tag,g.eq_of_in_part hS,hn.1,hn.2]
  · rintro (h1|h1)
    · rw [h1]
      exact ⟨mem_filter.mpr ⟨g.mem_parts _ _,fun h0 => hx (congrFun h0 d)⟩,hx⟩
    · rw [h1]
      exact ⟨mem_filter.mpr ⟨g.mem_parts _ _,fun h0 => hy (congrFun h0 d)⟩,hy⟩

theorem two_now (P : Finset E) (d : D) (now : ℚ) {t : ℚ} (ht : 0 ≤ t) :
    ((g.batch P now t).map (g.crossesFor d)).sum =
    2 * if g.walk P (g.ask d).1 (g.ask d).2 then 0 else t := by
  unfold batch
  split
  · let _ := g.data.codeV
    rw [List.map_map,list_total]
    simp only [Function.comp_apply,crossesFor]
    rw [← sum_filter,named_blocks]
    split
    · simp
    next h =>
      rw [sum_pair (mt g.block_eq.mp h)]
      ring
  next h =>
    rw [le_antisymm (le_of_not_gt h) ht]
    simp

theorem named_time (hh : g.Progress P w h) (now : ℚ) (d : D) :
    ((g.records h P now).map (g.crossesFor d)).sum =
      2*g.untilJoined h P (g.ask d).1 (g.ask d).2 := by
  induction hh generalizing now with
  | done => simp [records,untilJoined]
  | tick _ _ ht _ _ _ ih =>
    rw [records,List.map_append,List.sum_append,two_now _ _ _ ht,ih,untilJoined]
    ring

theorem cumulative (hh : g.Progress P w h) (d : D) :
    let z := g.records h P 0
    timeOn univ (g.word z.get) (duration z.get) d =
      2*g.untilJoined h P (g.ask d).1 (g.ask d).2 := by
  intro z
  unfold timeOn
  rw [sum_filter]
  change ∑ i, g.crossesFor d (z.get i) = _
  rw [sum_get]
  exact named_time hh _ d

variable [Fintype D]

def fee (g : Net V E D) (Z : R → Stamp V) (A : Finset R) (j : Mask D) :=
  let Y := g.exposure Z A j
  let S := (univ.filter fun i => j i ≠ 0).image
    (fun d => timeOn A (g.word Z) (duration Z) d)
  if hs : S.Nonempty then min Y (S.max' hs-Y) else Y

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem time_le {j : Mask D} {d : D} (hd : j d ≠ 0) :
    g.exposure Z A j ≤ timeOn A (g.word Z) (duration Z) d := by
  unfold timeOn
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1,by rw [h2]; exact hd⟩
  · exact fun i _ _ => (Z i).pos.le


omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem fee_spec (g : Net V E D) (Z : R → Stamp V) (A : Finset R) :
    g.protectedFee Z A (g.fee Z A) ∧
    ∀ j, 0 ≤ g.fee Z A j ∧ g.fee Z A j ≤ g.exposure Z A j := by
  let M := fun j : Mask D => (univ.filter fun i => j i ≠ 0).image
    (fun d => timeOn A (g.word Z) (duration Z) d)
  have cap (j : Mask D) (hj : (M j).Nonempty) :
      g.exposure Z A j ≤ (M j).max' hj := by
    obtain ⟨d,hd,_⟩ := mem_image.mp (hj.choose_spec)
    apply (time_le (mem_filter.mp hd).2).trans
    exact le_max' (M j) _ (mem_image.mpr ⟨d,hd,rfl⟩)
  constructor
  · intro j
    unfold fee
    dsimp only
    split
    next hi =>
      rcases le_total (g.exposure Z A j) ((M j).max' hi-g.exposure Z A j) with h1|h1
      · left; rw [min_eq_left h1]
      · right
        rw [min_eq_right h1]
        refine ⟨sub_nonneg.mpr (cap j hi),?_⟩
        intro d hd
        rw [sub_add_cancel]
        exact le_max' (M j) _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩,rfl⟩)
    next => exact .inl le_rfl
  · intro j
    have hn : 0 ≤ g.exposure Z A j := sum_nonneg fun _ _ => (Stamp.pos _).le
    unfold fee
    dsimp only
    split
    next hi => exact ⟨le_min hn (sub_nonneg.mpr (cap j hi)),min_le_left _ _⟩
    next => exact ⟨hn,le_rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem fee_equal {j : Mask D} (hj : j ≠ 0) {t : ℚ}
    (ht : ∀ i, j i ≠ 0 → timeOn A (g.word Z) (duration Z) i = 2*t) :
    g.fee Z A j = min (g.exposure Z A j) (2*t - g.exposure Z A j) := by
  let M := (univ.filter fun i => j i ≠ 0).image
    (fun d => timeOn A (g.word Z) (duration Z) d)
  obtain ⟨i,hi⟩ : ∃ i, j i ≠ 0 := by by_contra! hn; exact hj (funext hn)
  have hne : M.Nonempty := ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
  have he : M.max' hne = 2*t := by
    obtain ⟨d,hd,hd'⟩ := mem_image.mp (max'_mem M hne)
    exact hd'.symm.trans (ht _ (mem_filter.mp hd).2)
  unfold fee
  dsimp only
  rw [dite_eq_left hne,he]

end
end R67.Net
