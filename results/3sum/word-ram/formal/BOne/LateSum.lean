import BOne.EarlySum

/-! The third-stage trial may be rejected. Its newly proposed tail row
does not change the bucket size bound. All original source keys, not
just the collision-free subset, enter the trial score. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 7000
open scoped Classical
namespace BOne.Preview
open Finset Word3.Rank Size
variable {p m s h l d k t : ℕ} [Fact p.Prime]

def dense (p m s : ℕ) (ht : t ≤ rest m s) :
    Link p m s (high m s) (middle m s+t) where
  hi := (Seven.flatten p _ _).symm.toAddMonoidHom
  lo := (Seven.flatten p _ _).symm.toAddMonoidHom.comp (mainPart p (middle m s) t)
  tint := (paintAxis p m s).toAddMonoidHom.comp ((pad p ht).comp (lastPart p (middle m s) t))
  hi_inj := (Seven.flatten p _ _).symm.injective
  inj := by
    intro u v e a
    exact separated (l:=middle m s) (t:=t) ((Seven.flatten p (Seven.siteBits*m) s).symm.injective e)
      (pad_inj ht ((paintAxis p m s).injective a))

variable (D : Data ℤ p d) (P : Plan p d h l) (R : Engine p m s) (F : Link p m s h l)

structure Bounds (K : ℕ) : Prop where
  a : (left D P F).bounded K
  b : (right D P F).bounded K
  c : (targets D P F).bounded K

def late (K : ℕ) (c : ℤ) (u : Dig p h) (f g : ℤ → ℤ) :=
  let a := left D P F
  let b := right D P F
  let w := targets D P F
  ∑ i ∈ range K, ∑ j ∈ range K, R (Buckets.layer a b w f g i j (w.index c))
      (w.site c) (F.scanY (P.full (D.z c)) u)

theorem late_ok {K : ℕ} (he : Exact R) (hb : Bounds D P F K)
    (c : ℤ) (hc : c ∈ D.target) (u : Dig p h) (f g : ℤ → ℤ) :
    late D P R F K c u f g = sumAt D P c u f g ∧
      (targets D P F).index c < K := by
  refine ⟨?_,hb.c.lt hc⟩
  refine Eq.trans (b:=Buckets.recombine (left D P F) (right D P F) (targets D P F) K
    f g c (F.scanY (P.full (D.z c)) u)) ?_ ?_
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => he _ _ _
  rw [Buckets.cooked hb.a hb.b _ _ _ (show c ∈ (targets D P F).keys from hc),kept_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Buckets.okay,left,right,targets,Adapter.box,Function.comp_apply,F.gate]

abbrev Prefix (p d m s t : ℕ) := Plan p d (high m s) (middle m s + t)

def Extends (k : ℕ) (Q : Prefix p d m s t) :=
  Q.high = (D.middle k (high m s) (middle m s)).high ∧
  middleMap (middle m s) t Q = (D.middle k (high m s) (middle m s)).low

theorem prefix_extends {E : Type} {u : ℕ} (S : Returns E p d u) (k m s t : ℕ) :
    Extends (m:=m) (s:=s) (t:=t) D k (D.finish k (high m s) (middle m s) S t).1 := by
  have g := D.finish_nested S k (high m s) (middle m s) t
  exact ⟨g.1.trans (D.middle_high k _ _).symm,g.2.1⟩

theorem trial_extends {Q : Prefix p d m s t} (he : Extends (m:=m) (s:=s) (t:=t) D k Q)
    (r : Row p d) : Extends (m:=m) (s:=s) (t:=t+1) D k (Q.lowStep r) :=
  ⟨he.1,(middle_step Q r).trans he.2⟩

theorem unchanged {Q : Prefix p d m s t} (ht : t ≤ rest m s)
    (he : Extends (m:=m) (s:=s) (t:=t) D k Q) (v : Dig p d) :
    (dense p m s ht).loc (Q.full v) =
      mapPosition p m s ((D.middle k (high m s) (middle m s)).full v) := by
  change mapPosition p m s (Q.high v, middleMap (middle m s) t Q v) = _
  rw [he.1,he.2]
  rfl

structure Small (m s k : ℕ) : Prop where
  fibered : ∀ u : LH p m s × Dig p (middle m s),
    let A := D.middle k (high m s) (middle m s)
    (fiber D.left (A.full ∘ D.x) u).card ≤ p^k ∧
      (fiber D.right (A.full ∘ D.y) u).card ≤ p^k ∧
      (fiber D.target (A.full ∘ D.z) u).card ≤ p^k

theorem small_preserved (h0 : Small D m s k) {Q : Prefix p d m s t} (ht : t ≤ rest m s)
    (he : Extends (m:=m) (s:=s) (t:=t) D k Q) : Bounds D Q (dense p m s ht) (p^k) := by
  let A := D.middle k (high m s) (middle m s)
  let F := dense p m s ht
  let M := mapPosition p m s
  exact ⟨F.transfer _ (Subset.refl _) (A.full ∘ D.x) M M.injective
      (fun i => unchanged D ht he (D.x i)) (fun u => (h0.fibered u).1),
    F.transfer _ (Subset.refl _) (A.full ∘ D.y) M M.injective
      (fun i => unchanged D ht he (D.y i)) (fun u => (h0.fibered u).2.1),
    F.transfer _ (Subset.refl _) (A.full ∘ D.z) M M.injective
      (fun i => unchanged D ht he (D.z i)) (fun u => (h0.fibered u).2.2)⟩

end BOne.Preview
