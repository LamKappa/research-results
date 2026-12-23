module

public import OFT.Shift
public import OFT.Charge

/-! For each integer level k, a job is late if the online processor has
not run a class at least k since that job was released. In this account
D is the offline minus online service to the late set. This directly
maintains the capacity comparison, including at the right endpoint of
a high-class interval. The tags and heights are never read by the rule. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {I : Instance ι} {s v : State ι} {w : Pile ι}
  {B : Run ι} {h l : ι → ℤ} {k lo : ℤ} {β : ℕ} {Λ : ℝ} {i j y : ι}

def late (l : ι → ℤ) (k : ℤ) := univ.filter (fun i => l i < k)
@[simp] theorem mem_late : i ∈ late l k ↔ l i < k := by simp [late]

def delta (B : Run ι) (s : State ι) (l : ι → ℤ) (k : ℤ) :=
  ∑ i ∈ late l k, (B.y i s.t - s.x i)

def OldLow (w : Pile ι) (l : ι → ℤ) (k : ℤ) (i : ι) :=
  k ≤ l i ∧ i ∈ w.active ∧ w.c i < k

def missed (w : Pile ι) (h l : ι → ℤ) (k : ℤ) : Finset ι :=
  univ.filter (fun i => OldLow w l k i ∨ (k ≤ l i ∧ i ∈ w.Q ∧ h i < k))

@[simp] theorem mem_missed :
    i ∈ missed w h l k ↔ OldLow w l k i ∨ (k ≤ l i ∧ i ∈ w.Q ∧ h i < k) := by
  simp [missed]

structure Safe (B : Run ι) (s : State ι) (w : Pile ι) (h l : ι → ℤ)
    (Λ : ℝ) (k : ℤ) : Prop where
  cost : delta B s l k ≤ Λ * dy k
  unique : ∀ i j, OldLow w l k i → OldLow w l k j → j = i
  save : ∀ i, OldLow w l k i → delta B s l k ≤ s.x i
  two : (missed w h l k).card ≤ 2
  sharp : ∀ j ∈ w.Q, h j = k →
    delta B s l k ≤ 0 ∧ (∀ i, ¬ OldLow w l k i) ∧ (missed w h l k).card ≤ 1

structure Account (I : Instance ι) (B : Run ι) (β : ℕ) (Λ : ℝ) (lo : ℤ)
    (s : State ι) (w : Pile ι) (h l : ι → ℤ) : Prop where
  regular : w.Regular β h
  cap : ∀ i, s.x i ≤ Λ * dy (l i + 1)
  later : ∀ i, s.t < I.r i → l i = lo
  safe : ∀ k, lo < k → Safe B s w h l Λ k

namespace Instance

def Bottom (I : Instance ι) (lo : ℤ) :=
  ∀ s : State ι, I.OK s → ∀ i ∈ I.live s, lo < (I.stack s).c i

theorem same_head {g v : Gaps} (h : g <+: v) (hg : g ≠ []) (hv : v ≠ []) :
    v.head hv = g.head hg := by
  obtain ⟨w,rfl⟩ := h
  cases g with
  | nil => contradiction
  | cons => rfl

theorem has_bottom (I : Instance ι) : ∃ lo, I.Bottom lo := by
  let L (i : ι) := level ((I.g i).head (I.ne i))
  have h (s : State ι) (hs : I.OK s) (i : ι) (hi : i ∈ I.live s) :
      L i ≤ (I.stack s).c i := by
    let a := (I.board s).op i
    obtain ⟨z,hz⟩ := (hs.fit hi).exposed
    have hx : (I.g i).head (I.ne i) ∈ a.seen := by
      have e : (I.g i).head (I.ne i) = a.seen.head a.seen_ne := by
        have hp : a.seen <+: I.g i := ⟨z,hz⟩
        exact same_head hp a.seen_ne _
      rw [e]
      exact List.head_mem _
    exact level_le (I.pos i _ (List.head_mem _)) (le_maxGap hx)
  rcases (univ : Finset ι).eq_empty_or_nonempty with e|e
  · exact ⟨0,fun _ _ i _ => False.elim (notMem_empty i (e ▸ mem_univ i))⟩
  obtain ⟨j,_,hj⟩ := univ.exists_min_image L e
  exact ⟨L j-1,fun s hs i hi =>
    (sub_lt_self _ (by decide : (0:ℤ)<1)).trans_le ((hj _ (mem_univ _)).trans (h s hs i hi))⟩

def bump (I : Instance ι) (s : State ι) (l : ι → ℤ) (y i : ι) :=
  if I.r i ≤ s.t then max (l i) ((I.stack s).c y) else l i

def mark (I : Instance ι) (s : State ι) (lo : ℤ) (h : ι → ℤ) (y i : ι) :=
  if i ∈ ((I.stack s).press y).Q then (I.stack s).boost h y i else lo

theorem mark_wait (hi : i ∈ ((I.stack s).press y).Q) :
    I.mark s lo h y i = (I.stack s).boost h y i := by
  rw [mark,ite_eq_left hi]

theorem mark_new (hi : i ∉ ((I.stack s).press y).Q) : I.mark s lo h y i = lo := by
  rw [mark,ite_eq_right hi]

theorem mark_old (hl : lo < k) (he : I.mark s lo h y j = k) :
    j ∈ ((I.stack s).press y).Q ∧ (I.stack s).boost h y j = k := by
  by_cases hj : j ∈ ((I.stack s).press y).Q
  · exact ⟨hj,(mark_wait hj).symm.trans he⟩
  · exact False.elim (hl.ne ((mark_new hj).symm.trans he))

theorem bump_ge (I : Instance ι) (s : State ι) (l : ι → ℤ) (y i : ι) :
    l i ≤ I.bump s l y i := by
  unfold bump;split
  · exact le_max_left ..
  · exact le_rfl

theorem bump_small (hc : (I.stack s).c y < k) (i : ι) :
    I.bump s l y i < k ↔ l i < k := by
  unfold bump;split
  · simp [hc]
  · rfl

theorem bump_late (hc : (I.stack s).c y < k) : late (I.bump s l y) k = late l k := by
  ext i;rw [mem_late,mem_late,bump_small hc]

theorem Shift.regular (e : I.Shift s y v w) (r : (I.stack s).Regular β h)
    (m : (I.stack s).Move β y) (bot : I.Bottom lo) :
    w.Regular β (I.mark s lo h y) := by
  apply (r.pressed m).keep e.apart e.stillP (fun i hi => (e.wait i hi).1) e.stillC
    (fun i hi => (mark_wait hi).ge)
  intro i hi
  by_cases he : i ∈ ((I.stack s).press y).Q
  · rw [mark_wait he,(e.wait _ he).2]
    exact min_le_left ..
  · rw [mark_new he,e.cls]
    exact (bot _ e.valid i (e.active ▸ Pile.mem_active.mpr (Or.inr hi))).le

end Instance
end OFT
