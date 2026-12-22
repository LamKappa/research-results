import RP.SF167.Classes
import Mathlib.Algebra.BigOperators.Fin
/-! Turn the actual sequence of tight edges into a finite occurrence table.
No two positive time intervals are identified by an equality of their cuts. -/
namespace R67
noncomputable section
open Finset

structure Stamp (V : Type) where
  cut : V → Bit
  start : ℚ
  len : ℚ
  pos : 0 < len

namespace Net
variable {V E D R : Type} [DecidableEq E] (g : Net V E D)
def charge (z : Stamp V) (e : E) := g.cap z.cut e * z.len

structure Funded (P : Finset E) (Z : R → Stamp V) (A : Finset R) : Prop where
  old : ∀ i ∈ A, g.closed P (Z i).cut
  active : ∀ i ∈ A, g.sig (Z i).cut ≠ 0
  price : ∀ e, ∑ i ∈ A, g.charge (Z i) e ≤ g.cost e

omit [DecidableEq E] in
theorem charge_nn (z : Stamp V) (e : E) : 0 ≤ g.charge z e :=
  mul_nonneg (g.cap_nn _ _) z.pos.le

omit [DecidableEq E] in
theorem charge_eq {z : Stamp V} {e : E} (h : g.jump z.cut e ≠ 0) :
    g.charge z e = z.len := by simp [charge,cap,h]

omit [DecidableEq E] in
theorem funded_assign {P Z} {A B : Finset R} (h : g.Funded P Z A)
    (hb : B ⊆ A) (F : Finset E)
    (hit : ∀ i ∈ B, ∃ e ∈ F, g.jump (Z i).cut e ≠ 0) :
    ∑ i ∈ B, (Z i).len ≤ g.bill F := by
  have hc : ∑ i ∈ B, (Z i).len ≤ ∑ i ∈ B, ∑ e ∈ F, g.charge (Z i) e := by
    apply sum_le_sum
    intro i hi
    obtain ⟨e,he,hj⟩ := hit i hi
    exact (g.charge_eq (z:=Z i) hj).symm.trans_le
      (single_le_sum (f:=g.charge (Z i)) (fun j _ => g.charge_nn _ j) he)
  rw [sum_comm] at hc
  exact hc.trans (sum_le_sum fun e _ =>
    (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => g.charge_nn _ e)).trans (h.price e))

omit [DecidableEq E] in
theorem funded_single {P Z} {A : Finset R} (h : g.Funded P Z A)
    (F : Finset E) {i} (hi : i ∈ A) {e : E} (he : e ∈ F)
    (hj : g.jump (Z i).cut e ≠ 0) : (Z i).len ≤ g.bill F := by
  have h0 := g.funded_assign h (singleton_subset_iff.mpr hi) F
    (fun j hj' => (mem_singleton.mp hj') ▸ (show ∃ f ∈ F, g.jump (Z i).cut f ≠ 0 from ⟨e,he,hj⟩))
  simpa using h0

variable [Fintype V] [DecidableEq V]

def batch (P : Finset E) (now t : ℚ) : List (Stamp V) :=
  if ht : 0 < t then (@Finset.serial _ (@Finset.codeFinset _ g.data.codeV) (g.active P)).map (fun S => ⟨tag S,now,t,ht⟩) else []

def records : History E → Finset E → ℚ → List (Stamp V)
  | .done,_,_ => []
  | .tick i t h,P,now => g.batch P now t ++ records h (insert i P) (now+t)

theorem list_total {X : Type} [QCode X] (A : Finset X) (f : X → ℚ) :
    (A.serial.map f).sum = ∑ i ∈ A, f i := by
  classical
  simp

theorem total_batch (P : Finset E) (now : ℚ) {t : ℚ} (ht : 0 ≤ t) :
    ((g.batch P now t).map Stamp.len).sum = t * (g.active P).card := by
  unfold batch
  split
  · let _ := g.data.codeV
    rw [List.map_map,list_total]
    simp [mul_comm]
  next hn => simp [le_antisymm (le_of_not_gt hn) ht]

theorem charged_batch (P : Finset E) (now : ℚ) {t : ℚ} (ht : 0 ≤ t) (e : E) :
    ((g.batch P now t).map (fun z => g.charge z e)).sum = t * g.load P e := by
  unfold batch
  split
  · let _ := g.data.codeV
    rw [List.map_map,list_total]
    simp only [charge,Function.comp_apply,load,mul_sum,mul_comm]
  next hn => simp [le_antisymm (le_of_not_gt hn) ht]

theorem record_total {P h w} (hh : g.Progress P w h) (now : ℚ) :
    ((g.records h P now).map Stamp.len).sum = g.volume h P := by
  induction hh generalizing now with
  | done => rfl
  | tick _ _ hn _ _ _ ih =>
    rw [records,List.map_append,List.sum_append,g.total_batch _ _ hn,ih,volume]

theorem record_cost {P h w} (hh : g.Progress P w h) (hw : ∀ i, 0 ≤ w i)
    (now : ℚ) (e : E) :
    ((g.records h P now).map (fun z => g.charge z e)).sum ≤ w e := by
  induction hh generalizing now with
  | done => exact hw _
  | @tick P w i t h _ _ hn _ safe _ ih =>
    rw [records,List.map_append,List.sum_append,g.charged_batch _ _ hn]
    have h1 := ih safe (now+t)
    unfold updated at h1
    linarith only [h1]


theorem record_active {P h w} (hh : g.Progress P w h) (now : ℚ) (z : Stamp V)
    (hz : z ∈ g.records h P now) :
    g.closed P z.cut ∧ g.sig z.cut ≠ 0 ∧ now ≤ z.start := by
  induction hh generalizing now with
  | done => simp [records] at hz
  | @tick P w e t tail _ _ ht _ _ _ ih =>
    rw [records,List.mem_append] at hz
    rcases hz with hb|hb
    · unfold batch at hb
      split at hb
      · obtain ⟨S,hs,rfl⟩ := List.mem_map.mp hb
        let _ := g.data.codeV
        rw [mem_serial] at hs
        exact ⟨g.active_closed hs,g.active_need hs,le_rfl⟩
      · contradiction
    · obtain ⟨h1,h2,h3⟩ := ih (now+t) hb
      exact ⟨fun i hi => h1 i (mem_insert_of_mem hi),h2,(le_add_of_nonneg_right ht).trans h3⟩

theorem sum_get {X : Type} (l : List X) (f : X → ℚ) :
    (∑ i, f (l.get i)) = (l.map f).sum := by
  have hs := List.sum_ofFn (f:=fun i => f (l.get i))
  rw [← hs]
  have he := List.map_ofFn (f:=l.get) (g:=f)
  rw [List.ofFn_get] at he
  exact congrArg List.sum he.symm

variable [Fintype E]

theorem actual_records (hg : g.possible) (es : List E) (hall : ∀ e, e ∈ es)
    (P : Finset E) :
    let a := g.records (g.ordinary es P) P 0
    g.Funded P a.get univ ∧ (∑ i, (a.get i).len) = g.ordinaryY es P := by
  intro a
  have h0 := g.ordinary_spec hg es hall P
  have hr (i : Fin a.length) := g.record_active h0 0 _ (a.get_mem i)
  refine ⟨⟨fun i _ => (hr i).1,fun i _ => (hr i).2.1,?_⟩,?_⟩
  · intro e
    rw [sum_get a (fun z => g.charge z e)]
    exact g.record_cost h0 g.nn 0 e
  · rw [sum_get a Stamp.len]
    exact g.record_total h0 0

end Net
end
end R67
