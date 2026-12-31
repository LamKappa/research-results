import RP.SF167.Roster
import RP.SF167.StableExchange
import Mathlib.Data.Finset.Sum

namespace R67
abbrev TrialID (V E : Type) := E ⊕ V × V
end R67
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}
variable {Z L K' U' : Finset (TrialID V E)} {i' : TrialID V E}

/-- The right summand is for trial links. Only left IDs are shipped. -/
def overlay : Net V (TrialID V E) D :=
  letI := g.data.codeV
  letI := g.data.codeE
  ⟨g.data.reset inferInstance,Sum.elim g.ends id,g.ask,fun _ => 0,fun _ => le_rfl⟩

def realIds (V : Type) (F : Finset E) : Finset (TrialID V E) :=
  F.map Function.Embedding.inl

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
@[simp] theorem real_mem : Sum.inl e ∈ realIds V F ↔ e ∈ F := by
  simp [realIds]
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
@[simp] theorem fake_not_real {a : V × V} : Sum.inr a ∉ realIds V F := by
  simp [realIds]

omit [Fintype V] in
theorem real_walk : g.overlay.walk (realIds V F) x y ↔ g.walk F x y := by
  have hc (l : V → Bit) : g.overlay.closed (realIds V F) l ↔ g.closed F l := by
    constructor
    · exact fun h i hi => h (Sum.inl i) (real_mem.mpr hi)
    · intro h i hi
      cases i with
      | inl e => exact h e (real_mem.mp hi)
      | inr _ => exact (fake_not_real hi).elim
  simp only [walk_iff_cut,hc]

def physicalFee (P : Finset E) : TrialID V E → ℚ
  | Sum.inl e => if e ∈ P then 0 else g.cost e
  | Sum.inr _ => 0

def virtualFee (h : History E) (P : Finset E) : TrialID V E → ℚ
  | Sum.inl _ => 0
  | Sum.inr (x,y) => 2 * g.untilJoined h P x y

def realBill (P : Finset E) (Z : Finset (TrialID V E)) := ∑ a ∈ Z, g.physicalFee P a
def ghostBill (h : History E) (P : Finset E) (Z : Finset (TrialID V E)) :=
  ∑ a ∈ Z, g.virtualFee h P a

def ship (P : Finset E) (Z : Finset (TrialID V E)) := Z.toLeft \ P

omit [DecidableEq V] [Fintype V] in
theorem shipped (P : Finset E) (Z : Finset (TrialID V E)) :
    g.realBill P Z = g.bill (ship P Z) := by
  unfold realBill bill ship
  conv_lhs => rw [← toLeft_disjSum_toRight (u:=Z),sum_disjSum]
  simp only [physicalFee,sum_const_zero,add_zero]
  have he : Z.toLeft \ P = Z.toLeft.filter fun x => x ∉ P := by ext; simp
  rw [he,sum_filter]
  simp

omit [Fintype V] [DecidableEq V] in
theorem real_charge (P F : Finset E) : g.realBill P (realIds V (P ∪ F)) ≤ g.bill F := by
  rw [shipped]
  apply g.bill_mono
  intro i hi
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
  exact (mem_union.mp (real_mem.mp (mem_toLeft.mp h1))).resolve_left h2

omit [Fintype V] [DecidableEq V] in
theorem virtual_add {i : E} {t : ℚ} (h : History E) (P : Finset E)
    (Z : Finset (TrialID V E)) :
    g.ghostBill (.tick i t h) P Z = g.ghostBill h (insert i P) Z +
      2*t*((Z.filter fun a => a.isRight ∧
        ¬g.walk P (g.overlay.ends a).1 (g.overlay.ends a).2).card:ℚ) := by
  let f (a : TrialID V E) := a.isRight ∧ ¬g.walk P (g.overlay.ends a).1 (g.overlay.ends a).2
  have he (a : TrialID V E) : g.virtualFee (.tick i t h) P a =
      g.virtualFee h (insert i P) a + if f a then 2*t else 0 := by
    rcases a with e|⟨x,y⟩
    · simp [virtualFee,f]
    · simp only [virtualFee,untilJoined,f,overlay,Sum.elim_inr,id_eq,Sum.isRight_inr,
        true_and]
      split <;> ring
  unfold ghostBill
  rw [sum_congr rfl (fun a _ => he a),sum_add_distrib,← sum_filter,sum_const,
    nsmul_eq_mul,mul_comm _ (2*t)]

end
end R67.Net
