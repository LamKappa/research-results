import DD.Scale.Quotient
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Network V E} {P F : Finset E} {A : Finset (Edge V E)} {f : V → V}
  {x y z r : V} {T U M : Finset V} {vs : List V} {es : List E}
  {b : ℚ} {w : E → ℚ} {a : ℝ}

omit [DecidableEq V] in
theorem source {i : E} {d : Bool} {v : V} (m : (some i,d,v) ∈ A) : i ∈ projection A :=
  mem_biUnion.mpr ⟨_,m,mem_singleton_self _⟩

omit [DecidableEq E] in
theorem collected {v : V} (m : spoke v ∈ A) : v ∈ heads A :=
  mem_biUnion.mpr ⟨_,m,mem_singleton_self _⟩

omit [DecidableEq V] [DecidableEq E] in
theorem no_spokes (p : ∀ i, 0 ≤ w i) (bn : 0 ≤ b)
    (feeLimit : bill (fee (charge w b)) A < b) : ∀ v, spoke v ∉ A := by
  intro v h
  have q := price_mono (nn (charges p bn)) (singleton_subset_iff.mpr h)
  have t : (b:ℝ) ≤ bill (fee (charge w b)) A := by
    simpa [spoke,charge,bill,fee] using q
  exact feeLimit.not_ge t

theorem identification (k : Level G (fee w) T F a f)
    (closed : ∀ x ∈ T, ∀ y ∈ T, Reach G (projection A) x y → f x = f y)
    (all : ∀ i, spoke i ∉ A) (m : x ∈ T) (d : Reach (augment G f r) A x y) :
    ∃ u ∈ T, f u = f x ∧ Reach G (projection A) u y := by
  induction d with
  | refl => exact ⟨x,m,rfl,.refl⟩
  | @tail z y _ link ih =>
    obtain ⟨u,h,a,v⟩ := ih
    obtain ⟨⟨i,g,b⟩,mi,o⟩ := link
    have s : (i,g,b) ∈ A := of_decide_eq_true mi
    cases i with
    | some e => exact ⟨u,h,a,v.trans (step (source s) o)⟩
    | none =>
      cases g
      · change (b,f b) = (z,y) ∨ (b,f b) = (y,z) at o
        have t : ∀ l ∈ T, ∀ q ∈ T, f l = f q → Reach G (projection A) u l →
            ∃ p ∈ T, f p = f x ∧ Reach G (projection A) p q := by
          intro l hl q hq eq p
          exact ⟨q,hq,eq.symm.trans ((closed u h l hl p).symm.trans a),.refl⟩
        by_cases hb : b ∈ T
        · rcases o with g|g
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
            exact t _ hb _ (k.within hb) (k.fixed _).symm v
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
            exact t _ (k.within hb) _ hb (k.fixed _) v
        · rw [k.outside hb] at o
          have eq : z = y := by rcases o with g|g <;> cases g <;> rfl
          exact ⟨u,h,a,eq ▸ v⟩
      · exact (all b s).elim

theorem apart (k : Level G (fee w) T F a f) (p : ∀ i, 0 ≤ w i)
    (bn : 0 ≤ b) (al : a ≤ b) (full : ∀ e, e ∈ F)
    (d : Reach (augment G f r) A x y) (cost : bill (fee (charge w b)) A < a)
    (m : x ∈ T.image f) (n : y ∈ T.image f) : x = y := by
  have e : bill (fee w) (projection A) ≤ a := by
    have nn : (0:ℝ) ≤ (heads A).card * (b:ℝ) := mul_nonneg (Nat.cast_nonneg _)
      (by exact_mod_cast bn)
    exact (le_add_of_nonneg_right nn).trans ((read_bill p bn A).trans cost.le)
  have same : ∀ x ∈ T, ∀ y ∈ T, Reach G (projection A) x y → f x = f y :=
    fun _ x _ y h => k.short _ x _ y ⟨_,fun z _ => full z,h,e⟩
  obtain ⟨u,l,d,h⟩ := identification k same (no_spokes p bn (cost.trans_le al))
    (k.class_sub m) d
  exact (k.returns m).symm.trans (d.symm.trans ((same _ l _ (k.class_sub n) h).trans (k.returns n)))

theorem counting (av : ∀ v, v ∈ vs) (ea : ∀ e, e ∈ es)
    (h : spans (augment G f r) A (insert r (U.image f))) :
    size U (colors G f r vs es (projection A)) ≤ (heads A).card + 1 := by
  let j := colors G f r vs es (projection A)
  let Z := insert (j r) ((heads A).image j)
  have k (v) (d : Reach (augment G f r) A r v) : j v ∈ Z := by
    induction d with
    | refl => exact mem_insert_self ..
    | @tail u v _ link ih =>
      obtain ⟨⟨i,b,z⟩,m,g⟩ := link
      have s : (i,b,z) ∈ A := of_decide_eq_true m
      cases i with
      | some t =>
        have e : j u = j v := embedded_eq f r vs ea (step (source s) g)
        exact e ▸ ih
      | none =>
        cases b
        · have eq : j z = j (f z) := (colors_iff ea ..).mpr
            (pins _ _ _ _ _ (List.mem_toFinset.mpr (av z)))
          change (z,f z) = (u,v) ∨ (z,f z) = (v,u) at g
          have e : j u = j v := by rcases g with p|p <;> cases p;exact eq;exact eq.symm
          exact e ▸ ih
        · change (z,r) = (u,v) ∨ (z,r) = (v,u) at g
          rcases g with p|p
          · cases p;exact mem_insert_self ..
          · cases p;exact mem_insert_of_mem (mem_image_of_mem _ (collected s))
  have cover : U.image j ⊆ Z := by
    apply image_subset_iff.mpr
    intro i hi
    have eq : j i = j (f i) := (colors_iff ea ..).mpr
      (pins _ _ _ _ _ (List.mem_toFinset.mpr (av i)))
    rw [eq]
    exact k _ (h r (mem_insert_self ..) _ (mem_insert_of_mem (mem_image_of_mem _ hi)))
  exact (card_le_card cover).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))
end
end DD.Scale
