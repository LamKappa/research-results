import RP.SF165.Rate.Graph.Force

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e i j : E}
  {Z : Zone G h} {r : Bool} {S : Finset V} {p : Bool → E} {W : Submodule Bit M}

def small (Z : Zone G h) (U : Finset E) := U.filter fun i => ¬Z.High i

theorem cap_three {f : Bool → E} {u : E → ℤ}
    (hu : Z.Stream f u) (ha : Z.attached false S=∅) (hb : Z.attached true S=∅)
    (ht : (Z.along S).card=3) (he : ∀ i ∈ Z.along S,Full u i) : False := by
  obtain ⟨i,j,k,hi,hj,hk,h⟩ := card_eq_three.mp ht
  have hm (a) (ha : a ∈ Z.along S) := (full_iff (mem_along.mp ha).2).mp (he _ ha)
  have a := hm i (by rw [h];simp)
  have b := hm j (by rw [h];simp)
  have d := hm k (by rw [h];simp)
  have g := hu.cut_value S
  rw [h,sum_insert (by simp [hi,hj]),sum_pair hk,empty_load ha,empty_load hb] at g
  omega

variable [Fintype V]

theorem cover_edge (c : Code G v) (hp : Z.Order p) (hg : Z.Eligible v W p e) :
    ∃ f u,Z.Stream f u ∧ Full u e := by
  rcases hg with h|⟨r,i,S,hi,hS,hw,he⟩
  · obtain ⟨u,hu⟩ := stream_exists c hp
    exact ⟨_,u,hu,h.used c hu⟩
  obtain ⟨u,hu⟩ := stream_exists c (hp.assign hi.1)
  exact ⟨_,u,hu,hS.used hu (Function.update_self ..) hw he⟩

theorem empty_two (c : Code G v) (hp : Z.Order p)
    (ha : Z.attached false S=∅) (hb : Z.attached true S=∅)
    (ht : (Z.along S).card=3) (he : ∀ i ∈ Z.along S,Z.Eligible v W p i) :
    2 ≤ (Z.small (Z.along S)).card := by
  by_contra! h
  rcases (Z.small (Z.along S)).eq_empty_or_nonempty with h₀|hn
  · obtain ⟨u,hu⟩ := stream_exists c hp
    refine cap_three hu ha hb ht ?_
    intro e hi
    have hh : Z.High e := by
      by_contra hh
      have hx : e ∈ Z.small (Z.along S) := mem_filter.mpr ⟨hi,hh⟩
      simp [h₀] at hx
    exact hh.used c hu
  have hpos := card_pos.mpr hn
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (Z.small (Z.along S)).card=1 by omega)
  obtain ⟨f,u,hu,hv⟩ := cover_edge c hp (he i
    (mem_filter.mp (show i ∈ Z.small (Z.along S) by rw [hi];simp)).1)
  refine cap_three hu ha hb ht ?_
  intro e hg
  by_cases hh : Z.High e
  · exact hh.used c hu
  have h₁ : e=i := mem_singleton.mp (hi ▸ mem_filter.mpr ⟨hg,hh⟩)
  exact h₁.symm ▸ hv

theorem partial_one (c : Code G v) (hp : Z.Order p) (ha : Z.Half r S i) :
    1 ≤ (Z.small (Z.along S)).card := by
  by_contra! h
  have hh : ∀ e ∈ Z.along S,Z.High e := by
    intro e he
    by_contra hn
    have ht := card_pos.mpr (show (Z.small (Z.along S)).Nonempty from
      ⟨e,mem_filter.mpr ⟨he,hn⟩⟩)
    omega
  obtain ⟨j,hj,hmem,_⟩ := port_partner c ha.1 ha.2.1
  have hj' : j ∈ Z.ports r := by rw [hmem]; simp
  obtain ⟨u,hu⟩ := stream_exists c (hp.assign ha.1)
  obtain ⟨w,hw⟩ := stream_exists c (hp.assign hj')
  have eq : ∑ e ∈ Z.along S,G.outward u S e = ∑ e ∈ Z.along S,G.outward w S e := by
    apply sum_congr rfl
    intro e he
    simp only [Ends.outward,(hh e he).fixed c hu hw]
  rw [hu.cut_value,hw.cut_value] at eq
  have hu' : Z.load (Function.update p r i) r S = 2 := by simp [ha.load_eq]
  have hw' : Z.load (Function.update p r j) r S = 1 := by simp [ha.load_eq,hj]
  have hx : Z.load (Function.update p r i) (!r) S =
      Z.load (Function.update p r j) (!r) S := by
    have hne : (!r) ≠ r := by cases r <;> decide
    unfold load
    rw [Function.update_of_ne hne,Function.update_of_ne hne]
  cases r
  · rw [Bool.not_false] at hx;omega
  rw [Bool.not_true] at hx;omega

theorem both_two (c : Code G v) (hl : Z.Half false S i) (hr : Z.Half true S j)
    (ht : (Z.along S).card=2) : 2 ≤ (Z.small (Z.along S)).card := by
  obtain ⟨i',hi,ei,_⟩ := port_partner c hl.1 hl.2.1
  obtain ⟨j',hj,ej,_⟩ := port_partner c hr.1 hr.2.1
  have hi' : i' ∈ Z.ports false := by rw [ei];simp
  have hj' : j' ∈ Z.ports true := by rw [ej];simp
  let f := fun b : Bool => if b then j' else i
  let g := fun b : Bool => if b then j else i'
  have hf : Z.Order f := by rintro (_|_); exact hl.1; exact hj'
  have hg : Z.Order g := by rintro (_|_); exact hi'; exact hr.1
  obtain ⟨u,hu⟩ := stream_exists c hf
  obtain ⟨w,hw⟩ := stream_exists c hg
  have dis : ∀ e ∈ Z.along S, ¬Z.High e := by
    intro e he hh
    have hcard := card_erase_of_mem he
    rw [ht] at hcard
    obtain ⟨a,ha⟩ := card_eq_one.mp hcard
    have ham : a ∈ Z.along S :=
      mem_of_mem_erase (show a ∈ (Z.along S).erase e by rw [ha];simp)
    have hb := G.outward_bounds hu.bound (mem_along.mp ham).1 S
    have hc := G.outward_bounds hw.bound (mem_along.mp ham).1 S
    have h₁ := hu.cut_value S
    have h₂ := hw.cut_value S
    rw [← sum_erase_add _ _ he,ha,sum_singleton,hl.load_eq,hr.load_eq] at h₁ h₂
    simp only [f,g,Bool.false_eq_true,ite_false,ite_true,hi,hj,ite_eq_left rfl] at h₁ h₂
    have hz := (full_iff (mem_along.mp he).2).mp (hh.used c hu)
    have heq : G.outward u S e = G.outward w S e := by
      simp only [Ends.outward,hh.fixed c hu hw]
    omega
  rw [small,filter_true_of_mem dis,ht]

end
end R65.Rate.Graph.Zone
