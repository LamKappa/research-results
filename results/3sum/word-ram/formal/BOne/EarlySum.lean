import BOne.Moments
import Word3.RankGrouping

/-! During high and positional row trials many original keys can occupy
one site. Merge the weights before the call. Only zero colours are
assigned to this call. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
open scoped Classical
namespace BOne.Preview
open Finset Word3.Rank
variable {H E U C : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
  [AddCommGroup C] [DecidableEq H] [DecidableEq E] [Fintype E]

def merge (X : Finset ℤ) (a : ℤ → Site H E) (f : ℤ → ℤ) (z : Site H E) :=
  ∑ i ∈ X, if a i = z then f i else 0

def plain (X Y : Finset ℤ) (a b : ℤ → Site H E) (f g : ℤ → ℤ) : Cells H E U C :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 0,merge X a f,merge Y b g⟩

theorem merged (X Y : Finset ℤ) (a b : ℤ → Site H E) (f g : ℤ → ℤ) (z : Site H E) (y : H) :
    (plain X Y a b f g : Cells H E U C).raw z y =
      ∑ i ∈ X, ∑ j ∈ Y, if a i+b j = z ∧ (b j).1 = y then f i * g j else 0 := by
  simp only [plain,Cells.raw,zero_add,ite_true,merge,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_eq_single (b j).2]
  · have h : b j = (y,(b j).2) ↔ (b j).1 = y := by simp [Prod.ext_iff]
    by_cases e : (b j).1 = y
    · subst y
      simp [eq_sub_iff_add_eq]
    · simp [h,e]
  · intro t ht
    have e : b j ≠ (y,t) := fun q => ht (congrArg Prod.snd q).symm
    simp [e]

variable {p m s h l d k : ℕ}
open Size
def pad (p : ℕ) {r v : ℕ} (_h : r ≤ v) : Dig p r →+ Dig p v where
  toFun f i := if u : i.val < r then f ⟨i.val,u⟩ else 0
  map_add' := by intro f g;funext i;by_cases u : i.val < r <;> simp [u]
  map_zero' := by funext i;by_cases u : i.val < r <;> simp [u]

theorem pad_inj {p r v : ℕ} (h : r ≤ v) : Function.Injective (pad p h) := by
  intro f g e
  funext i
  have t := congrFun e ⟨i.val,by omega⟩
  simpa [pad,i.isLt] using t

def stretch (p m s : ℕ) (hh : h ≤ high m s) (hl : l ≤ middle m s) :
    Adapter (Dig p h) (Dig p l) (GridHigh p m s) (GridSite p m s)
      (GridFront p m s) (GridTail p m s) where
  hi := (Seven.flatten p _ _).symm.toAddMonoidHom.comp (pad p hh)
  lo := (Seven.flatten p _ _).symm.toAddMonoidHom.comp (pad p hl)
  tint := 0
  hi_inj := (Seven.flatten p _ _).symm.injective.comp (pad_inj hh)
  inj := fun he _ => pad_inj hl ((Seven.flatten p (Seven.siteBits*m) s).symm.injective he)

abbrev Link (p m s h l : ℕ) :=
  Adapter (Dig p h) (Dig p l) (GridHigh p m s) (GridSite p m s)
    (GridFront p m s) (GridTail p m s)

variable [Fact p.Prime] (D : Word3.Rank.Data ℤ p d) (P : Word3.Rank.Plan p d h l)
  (R : Engine p m s) (F : Link p m s h l)
def left := F.box D.left (P.full ∘ D.x)
def right := F.box D.right (P.full ∘ D.y)
def targets := F.box D.target (P.full ∘ D.z)

def sumAt (c : ℤ) (u : Dig p h) (f g : ℤ → ℤ) :=
  ∑ q ∈ fiber (D.records P c) (P.high ∘ first D.x) u, f q.1 * g q.2

theorem kept_sum (c : ℤ) (u : Dig p h) (f g : ℤ → ℤ) :
    sumAt D P c u f g =
      ∑ i ∈ D.left, ∑ j ∈ D.right,
        if (P.full (D.x i)).1 = u ∧ P.full (D.x i)+P.full (D.y j) = P.full (D.z c)
          then f i*g j else 0 := by
  rw [sumAt,fiber,Data.records,kept,filter_filter,sum_filter,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Word3.Rank.residual,Function.comp_apply,first,map_sub,map_add,sub_eq_zero]
  exact if_congr and_comm rfl rfl

def early (c : ℤ) (u : Dig p h) (f g : ℤ → ℤ) :=
  let a := left D P F
  let b := right D P F
  R (plain D.left D.right a.site b.site f g) ((targets D P F).site c)
    (F.scanY (P.full (D.z c)) u)

theorem early_ok (he : Exact R) (h0 : F.tint = 0)
    (c : ℤ) (u : Dig p h) (f g : ℤ → ℤ) :
    early D P R F c u f g = sumAt D P c u f g := by
  unfold early
  dsimp only
  rw [he,merged,kept_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hh := F.gate (P.full (D.x i)) (P.full (D.y j)) (P.full (D.z c)) u
  rw [h0] at hh
  simp only [AddMonoidHom.zero_apply,zero_add,and_true] at hh
  simp only [left,right,targets,Adapter.box,Function.comp_apply,hh]

end BOne.Preview
