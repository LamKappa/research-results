import BOne.Layers
import Word3.Rank

/-! A change of coordinates from the W1 choice of the left high cell
to B1's right high cell. The labels of the two sources are never
identified, even on equal values. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open Finset Word3 Word3.Labels Word3.Rank Word3.Grouped

structure Adapter (A L H E U C : Type)
    [AddCommGroup A] [AddCommGroup L] [AddCommGroup H] [AddCommGroup E]
    [AddCommGroup U] [AddCommGroup C] where
  hi : A →+ H
  lo : L →+ E
  tint : L →+ (U × C)
  hi_inj : Function.Injective hi
  inj : ∀ {x y}, lo x = lo y → tint x = tint y → x = y

namespace Adapter
variable {A L H E U C : Type} [AddCommGroup A] [AddCommGroup L]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  (F : Adapter A L H E U C)

def loc (x : A × L) : Site H E := (F.hi x.1,F.lo x.2)

def box (s : Finset ℤ) (f : ℤ → A × L) : Buckets.Input H E U C :=
  ⟨s,fun x => F.loc (f x),fun x => F.tint (f x).2⟩

def scanY (z : A × L) (a : A) := F.hi z.1 - F.hi a

theorem gate (x y z : A × L) (a : A) :
    (F.loc x + F.loc y = F.loc z ∧ (F.loc y).1 = F.scanY z a ∧
      F.tint x.2 + F.tint y.2 = F.tint z.2) ↔ x.1 = a ∧ x+y = z := by
  constructor
  · rintro ⟨he,hv,hc⟩
    have h1 : F.hi x.1 + F.hi y.1 = F.hi z.1 := congrArg Prod.fst he
    have h2 : F.lo x.2 + F.lo y.2 = F.lo z.2 := congrArg Prod.snd he
    have ht : F.hi y.1 = F.hi z.1-F.hi a := hv
    have hx : x.1 = a :=
      F.hi_inj (add_right_cancel (h1.trans ((eq_sub_iff_add_eq'.mp ht).symm)))
    exact ⟨hx,Prod.ext (F.hi_inj ((map_add _ _ _).trans h1))
      (F.inj ((map_add _ _ _).trans h2) ((map_add _ _ _).trans hc))⟩
  · rintro ⟨rfl,rfl⟩
    simp [loc,scanY]

variable [DecidableEq A] [DecidableEq L] [DecidableEq H] [DecidableEq E]
  [Fintype E] {K : ℕ}

omit [DecidableEq A] [DecidableEq L] [Fintype E] in
theorem transfer {R : Type} [DecidableEq R] (tag : ℤ → A × L)
    {U₀ U₁ : Finset ℤ} (incl : U₀ ⊆ U₁)
    (f : ℤ → R) (embed : R → H × E) (hi : Function.Injective embed)
    (eq : ∀ v, F.loc (tag v) = embed (f v))
    (h : ∀ r, (fiber U₁ f r).card ≤ K) :
    (F.box U₀ tag).bounded K := by
  intro z
  by_cases hh : ∃ r, embed r = z
  · obtain ⟨r,rfl⟩ := hh
    apply le_trans _ (h r)
    apply card_le_card
    intro a ha
    obtain ⟨hm,ht⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨incl hm,hi ((eq a).symm.trans ht)⟩
  · have e : fiber U₀ (F.loc ∘ tag) z = ∅ := by
      ext a
      simp only [fiber,mem_filter,Function.comp_apply,eq,notMem_empty,iff_false]
      exact fun w => hh ⟨_,w.2⟩
    change (fiber U₀ (F.loc ∘ tag) z).card ≤ K
    rw [e];simp

def lookup (x : Instance) (T : Tags A L) (K : ℕ)
    (z : ℤ) (a : A) (f g : ℤ → ℤ) :=
  Buckets.recombine (F.box (singles (keys x.A) T.left) T.left)
    (F.box (singles (keys x.B) T.right) T.right)
    (F.box (keys x.C) T.target) K f g z (F.scanY (T.target z) a)

theorem live_lookup (x : Instance) (T : Tags A L)
    (hx : (F.box (singles (keys x.A) T.left) T.left).bounded K)
    (hy : (F.box (singles (keys x.B) T.right) T.right).bounded K)
    (j : Fin x.c) (a : A) (f g : ℤ → ℤ) :
    F.lookup x T K (x.C j) a f g = Word3.Zero.bilinear (live x T (x.C j) a) f g := by
  let X := singles (keys x.A) T.left
  let Y := singles (keys x.B) T.right
  let P := fun t : ℤ × ℤ => (T.left t.1).1 = a ∧ T.left t.1 + T.right t.2 = T.target (x.C j)
  have m : live x T (x.C j) a = (X ×ˢ Y).filter P := by
    ext t
    rw [live_iff,mem_filter,mem_product]
    unfold X Y P;tauto
  rw [lookup,Buckets.cooked hx hy _ _ _ (show x.C j ∈ (F.box (keys x.C) T.target).keys
     from key_mem _ j),Word3.Zero.bilinear,m,sum_filter,sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [Buckets.okay,box,F.gate]

end Adapter
end BOne
