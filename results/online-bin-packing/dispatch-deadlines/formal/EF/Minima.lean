import EF.Examples

/-! The certificate can be checked directly from the final size multisets. -/
noncomputable section
namespace OBP.EF.Batch
open Multiset

open Classical in
def smallest (b : Bag) : ℝ :=
  if h : b.toFinset.Nonempty then b.toFinset.min' h else 0

def MinTest (P : Pref) : Prop :=
  ∀ l, Plain P l → (l.map smallest).sum ≤ 1 →
    7 * ((l.length:ℝ)-1) ≤ 9 * (l.map Multiset.sum).sum

variable {P : Pref} {A : Online} {l : List Bag} {E W : Bag}

theorem minimum_of_member {b : Bag} {x : ℝ} (h : x ∈ b) :
    smallest b ∈ b ∧ smallest b ≤ x := by
  classical
  have hx := Multiset.mem_toFinset.mpr h
  have ne : b.toFinset.Nonempty := ⟨x,hx⟩
  rw [smallest,dite_eq_left ne]
  exact ⟨mem_toFinset.mp (Finset.min'_mem _ ne), Finset.min'_le _ _ hx⟩

theorem nonempty_bins (h : Plain P l) : ∀ b ∈ l, b ≠ 0 := by
  induction h with
  | nil => simp
  | fresh _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨by simp,ih⟩
  | reuse _ _ _ _ _ _ ih =>
    simp only [List.forall_mem_append,List.forall_mem_cons] at ih ⊢
    exact ⟨ih.1,by simp,ih.2.2⟩

theorem label_minimum (h : ∀ b ∈ l, b ≠ 0) :
    ∃ E W, Label l E W ∧ (l.map smallest).sum = E.sum := by
  induction l with
  | nil => exact ⟨0,0,.nil,by simp⟩
  | cons b l ih =>
    obtain ⟨hn,hr⟩ := List.forall_mem_cons.mp h
    obtain ⟨E,W,hw,he⟩ := ih hr
    obtain ⟨a,ha⟩ := exists_mem_of_ne_zero hn
    obtain ⟨s,hs⟩ := exists_cons_of_mem (minimum_of_member ha).1
    refine ⟨smallest b ::ₘ E,s+W,?_,by simp [he]⟩
    exact (congrArg (fun z => Label (z :: l) (smallest b ::ₘ E) (s+W)) hs).mpr (.cons hw)

theorem label_ineq (h : Label l E W) :
    (l.map smallest).sum ≤ E.sum ∧ (l.map Multiset.sum).sum = E.sum+W.sum := by
  induction h with
  | nil => simp
  | @cons l E W s b _ ih =>
    have h := (minimum_of_member (show s ∈ s ::ₘ b by simp)).2
    simp only [List.map_cons,List.sum_cons,sum_cons,sum_add]
    constructor <;> linarith [ih.1,ih.2]

theorem equivalent (P : Pref) : MinTest P ↔ Test P := by
  constructor
  · intro ok l E W plain lab he
    have h := ok _ plain ((label_ineq lab).1.trans he)
    linarith only [h,(label_ineq lab).2]
  intro ok l plain he
  obtain ⟨E,W,lab,h⟩ := label_minimum (nonempty_bins plain)
  rw [h] at he
  linarith only [ok _ _ _ plain lab he,(label_ineq lab).2]

theorem minima_characterization (act : Obeys A (select P)) :
    (MinTest P ↔ ∀ xs, Valid xs → 7*(cost A xs:ℝ) ≤ 16*opt xs) ∧
    (MinTest P ↔ ∃ C : ℝ, ∀ xs, Valid xs → (cost A xs:ℝ) ≤ 16/7*opt xs+C) ∧
    (¬ MinTest P → ∃ r : ℝ, 16/7 < r ∧ ∀ (C : ℝ) (m : ℕ),
      ∃ xs, Valid xs ∧ m ≤ opt xs ∧ r*(opt xs:ℝ)+C < cost A xs) := by
  rw [equivalent]
  exact ⟨criterion_abs act,criterion _ _ act,strict_failure act⟩

theorem contrast : MinTest ff ∧ ¬ MinTest bf :=
  ⟨(equivalent ff).mpr ff_passes,fun h => bf_fails ((equivalent bf).mp h)⟩

end OBP.EF.Batch
