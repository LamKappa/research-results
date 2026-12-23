module

public import OFT.JointLower

/-! Finite avoidance gives rational scales even when the fixed base
list is real. The statement about disjoint lists concerns real time. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset Function

theorem finite_entries (g : Gaps) : {x | Entry g x}.Finite := by
  refine ((Set.finite_Iic g.length).image (fun i => (g.take i).sum)).subset ?_
  rintro _ ⟨u,v,rfl,_,rfl⟩
  exact ⟨u.length,by simp,by simp⟩

theorem free_scale {b : ℝ} (hb : 1 < b) {s : Set ℝ} (hs : s.Finite) :
    ∃ a : ℚ, 1 < (a:ℝ) ∧ (a:ℝ) < b ∧ (a:ℝ) ∉ s := by
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn hb
  have hc1 : (1:ℚ) < c := by exact_mod_cast hc
  have h := Set.Infinite.image (Rat.cast_injective (α:=ℝ)).injOn (Set.Ioo_infinite hc1)
  obtain ⟨_,⟨a,⟨ha,ha'⟩,rfl⟩,he⟩ := h.exists_notMem_finite hs
  exact ⟨a,by exact_mod_cast ha,(show (a:ℝ) < c by exact_mod_cast ha').trans hc',he⟩

theorem choose_scales {ι : Type} [Fintype ι] {g : Gaps} (pg : Positive g)
    {b : ℝ} (hb : 1 < b) :
    ∃ σ : ι → ℚ, (∀ i, 1 ≤ (σ i : ℝ) ∧ (σ i : ℝ) ≤ b) ∧
      ∀ i j, i ≠ j → ∀ x y, Entry g x → Entry g y → (σ i:ℝ)*x ≠ (σ j:ℝ)*y := by
  classical
  have h (S : Finset ι) :
      ∃ σ : ι → ℚ, (∀ i, 1 ≤ (σ i : ℝ) ∧ (σ i : ℝ) ≤ b) ∧
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x y, Entry g x → Entry g y → (σ i:ℝ)*x ≠ (σ j:ℝ)*y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,by simp [hb.le],by simp⟩
    | @insert i S hi ih =>
      obtain ⟨σ,hσ,hd⟩ := ih
      let f (p : ι × ℝ × ℝ) := (σ p.1 : ℝ)*p.2.2/p.2.1
      have hs := (Set.finite_univ.prod ((finite_entries g).prod (finite_entries g))).image f
      obtain ⟨a,ha,ha',free⟩ := free_scale hb hs
      have diff (j : ι) (x y : ℝ) (hx : Entry g x) (hy : Entry g y) :
          (a:ℝ)*x ≠ (σ j:ℝ)*y := by
        intro he
        exact free ⟨(j,x,y),⟨Set.mem_univ _,hx,hy⟩,(div_eq_iff (hx.pos pg).ne').mpr he.symm⟩
      refine ⟨update σ i a,?_,?_⟩
      · intro j
        by_cases h : j = i
        · subst j;simp [ha.le,ha'.le]
        · rw [update_of_ne h];exact hσ j
      · intro j hj k hk hjk x y hx hy
        rcases mem_insert.mp hj with rfl|hj
        · rw [update_self,update_of_ne hjk.symm];exact diff k _ _ hx hy
        · have hj' : j ≠ i := ne_of_mem_of_not_mem hj hi
          rcases mem_insert.mp hk with rfl|hk
          · rw [update_self,update_of_ne hj'];exact (diff j _ _ hy hx).symm
          · rw [update_of_ne hj',update_of_ne (ne_of_mem_of_not_mem hk hi)]
            exact hd j hj k hk hjk x y hx hy
  obtain ⟨σ,hs,hd⟩ := h univ
  exact ⟨σ,hs,fun i j => hd i (mem_univ i) j (mem_univ j)⟩

def Menu.Scales {ι : Type} (I : Menu ι) (g : Gaps) (ε : ℝ) :=
  ∀ i, ∃ a : ℚ, 1 ≤ (a:ℝ) ∧ (a:ℝ) ≤ 1+ε ∧ I.g i = scale a g

theorem disjoint_synced {C L ε : ℝ} {g : Gaps} (pg : Positive g) (ng : g ≠ [])
    (hε : 0 < ε) (hL : LTerm g L) (h : C < L) :
    ∃ ι : Type, ∃ _ : Fintype ι, ∃ I : Menu ι,
      I.Valid false ∧ I.Scales g ε ∧ I.Disjoint ∧ I.Clears ∧ I.Hard false C := by
  rcases lt_or_ge C 1 with hc|hc
  · cases g with
    | nil => contradiction
    | cons a z =>
      obtain ⟨I,hv,he,hclock,hf⟩ := single_hard (slot:=false) pg (by simp) hc
      refine ⟨Unit,inferInstance,I,hv,fun i => ⟨1,by simp,by simp [hε.le],by simp [he i]⟩,?_,hclock,hf⟩
      exact fun i j h => False.elim (h (Subsingleton.elim _ _))
  obtain ⟨b,hb,n,M,_,_,force⟩ := force_scales pg hL hc h
  obtain ⟨σ,hσ,hd⟩ := choose_scales (ι:=Fin n ⊕ Fin M) pg (lt_min hb (by linarith : 1 < 1+ε))
  obtain ⟨I,hv,he,hclock,hf⟩ := force false (fun i => σ i)
    (fun i => ⟨(hσ i).1,(le_min_iff.mp (hσ i).2).1⟩) (by simp)
  refine ⟨_,inferInstance,I,hv,fun i => ⟨σ i,(hσ i).1,(le_min_iff.mp (hσ i).2).2,he i⟩,?_,hclock,hf⟩
  intro i j hij x hx hx'
  rw [he] at hx hx'
  obtain ⟨a,ha,rfl⟩ := unscale_entry hx
  obtain ⟨c,hh,eq⟩ := unscale_entry hx'
  exact hd i j hij _ _ ha hh eq

theorem disjoint_lower {C L ε : ℝ} {g : Gaps} (pg : Positive g) (ng : g ≠ [])
    (hε : 0 < ε) (hL : LTerm g L) (h : C < L) :
    ∃ ι : Type, ∃ _ : Fintype ι, ∃ I : Menu ι,
      I.Valid false ∧ I.Scales g ε ∧ I.Disjoint ∧ I.Hard false C := by
  obtain ⟨ι,ft,I,hv,hh,hd,_,he⟩ := disjoint_synced pg ng hε hL h
  exact ⟨ι,ft,I,hv,hh,hd,he⟩

end OFT
