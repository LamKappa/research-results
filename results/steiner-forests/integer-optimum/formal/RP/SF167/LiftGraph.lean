import RP.SF167.ColorSystem
import RP.SF167.Spine

namespace R67.Lift
open Finset
open scoped Classical
noncomputable section
abbrev Vertex (V I : Type) := V × Mask I
abbrev Arc (E D I : Type) := (E ⊕ D) × Mask I
abbrev Chord (E I : Type) := E × Mask I × Mask I

variable {V E D I : Type} [DecidableEq E] [Fintype I]
    (g : Net V E D) (P : Finset E) (σ : I → Mask D)
def ends : Arc E D I → Vertex V I × Vertex V I
  | (.inl e,x) => (((g.ends e).1,x),((g.ends e).2,x))
  | (.inr d,x) => (((g.ask d).1,x),((g.ask d).2,x-col σ d))
def tasks (g : Net V E D) (i : Chord E I) : Vertex V I × Vertex V I :=
  (((g.ends i.1).1,i.2.1),((g.ends i.1).2,i.2.2))
def toll (g : Net V E D) (P : Finset E) : Arc E D I → ℚ
  | (.inl e,_) => if e ∈ P then 0 else g.cost e
  | (.inr _,_) => 0

variable [DecidableEq D] [QCode D] [QCode E] [QCode I] [QCode V]
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
def lift : Net (Vertex V I) (Arc E D I) (Chord E I) where
  data := ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩
  ends := ends g σ
  ask := tasks g
  cost := toll g P
  nn := by rintro ⟨e|d,x⟩
           · change 0 ≤ if e ∈ P then 0 else g.cost e
             split <;> first | exact le_rfl | exact g.nn _
           exact le_rfl

def step (φ : V → Mask I) (e : E) : Arc E D I := (.inl e, φ (g.ends e).1)
def free (φ : V → Mask I) (d : D) : Arc E D I := (.inr d, φ (g.ask d).1)
def task (φ : V → Mask I) (e : E) : Chord E I := (e,φ (g.ends e).1,φ (g.ends e).2)
def moves (A : Finset E) (φ : V → Mask I) :=
  ((P ∪ A).image (step g φ)) ∪ univ.image (free g φ)

variable {g P σ} {φ : V → Mask I} {A B : Finset E}

theorem lift_closed (hp : consistent g P A σ φ)
    {z : Vertex V I → Bit} (hz : (lift g P σ).closed (moves g P A φ) z) :
    let l := fun x => z (x,φ x)
    g.closed P l ∧ g.closed A l ∧ g.sig l=0 := by
  intro l
  have hh : g.closed (P ∪ A) l := by
    intro e he
    have hc := hz _ (mem_union_left _ (mem_image_of_mem (step g φ) he))
    change z ((g.ends e).1,φ (g.ends e).1) = z ((g.ends e).2,φ (g.ends e).1) at hc
    have hl : φ (g.ends e).1 = φ (g.ends e).2 :=
      (mem_union.mp he).elim (hp.1.1 e) (hp.2 e)
    unfold l
    rw [← hl]
    exact hc
  refine ⟨(g.closed_union.mp hh).1,(g.closed_union.mp hh).2,?_⟩
  funext d
  have hc := hz _ (mem_union_right _ (mem_image_of_mem (free g φ) (mem_univ d)))
  change z ((g.ask d).1,φ (g.ask d).1) = z ((g.ask d).2,φ (g.ask d).1-col σ d) at hc
  rw [←hp.1.2 d,sub_sub_cancel] at hc
  exact sub_eq_zero.mpr hc

theorem lift_tasks (hp : consistent g P A σ φ) (ht : ∀ e ∈ B,boundary g P A e) :
    (lift g P σ).onNames ((B.image (task g φ))) (moves g P A φ) := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  apply (lift g P σ).walk_iff_cut.mpr
  intro z hz
  obtain ⟨hl,hb,hs⟩ := lift_closed hp hz
  exact sub_eq_zero.mp (ht e he _ hl hb hs)

theorem lift_bill (g : Net V E D) (P A : Finset E) (σ : I → Mask D) (φ : V → Mask I) :
    (lift g P σ).bill (moves g P A φ) ≤ g.bill A := by
  let J := lift g P σ
  apply (J.union_le ..).trans
  have he : J.bill (univ.image (free g φ))=0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨d,_,rfl⟩ := mem_image.mp hx
    rfl
  rw [he,add_zero]
  have hi : Function.Injective (step g φ) := fun _ _ h => Sum.inl.inj (congrArg Prod.fst h)
  rw [Net.bill,sum_image hi.injOn]
  have hh : ∑ e ∈ P ∪ A, J.cost (step g φ e) = ∑ e ∈ A,J.cost (step g φ e) := by
    symm
    apply sum_subset subset_union_right
    intro e he hn
    exact ite_eq_left ((mem_union.mp he).resolve_right hn)
  rw [hh]
  apply sum_le_sum
  intro e _
  change (if e ∈ P then 0 else g.cost e) ≤ g.cost e
  split <;> first | exact g.nn _ | rfl

end
end R67.Lift
