import RP.SF167.AtPort
namespace R67.Parcel
open Finset
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S S' L B : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D}

noncomputable section
variable {n : ℕ} {v u : Mask D → ℚ} {r : Mask D → Bool}

variable [QCode V] [Fintype E] {W : Finset (V × V)}

def doable (g : Net V E D) (A : Finset D) (W : Finset (V × V)) :=
  (∀ e ∈ W,Net.Band.Desk.can g univ e.1 e.2) ∧
  ∀ d ∈ A,Net.Band.Desk.can g.jobGraph W (g.ask d).1 (g.ask d).2

instance canDecide (g : Net V E D) (A : Finset D) (W : Finset (V × V)) :
    Decidable (doable g A W) := by unfold doable;infer_instance

omit [Fintype D] [DecidableEq D] [QCode V] in
theorem doable_iff : doable g A W ↔ Supplied g univ W ∧ g.licensed W A := by
  unfold doable
  simp only [Net.Band.Desk.can_test]
  rfl

def commissions (g : Net V E D) (A : Finset D) (n : ℕ) :=
  (bounded univ n).filter (doable g A)

omit [QCode V] in
theorem commissioned : W ∈ commissions g A n ↔
    W.card ≤ n ∧ Supplied g univ W ∧ g.licensed W A := by
  rw [commissions,mem_filter,bounded_iff,and_iff_right (subset_univ _),doable_iff]

def outcome (g : Net V E D) (A : Finset D) (n : ℕ) (pr : V × V → ℚ) (c : ℚ) :=
  ((commissions g A n).filter fun W => (∑ e ∈ W,pr e) < c).serial.head?

theorem realizes {pr : V × V → ℚ} {c : ℚ} (he : outcome g A n pr c=some W) :
    W.card ≤ n ∧ Supplied g univ W ∧ g.licensed W A ∧ (∑ e ∈ W,pr e)<c := by
  have hh := mem_serial.mp (List.mem_of_mem_head? he)
  obtain ⟨h,h₁⟩ := mem_filter.mp hh
  obtain ⟨hc,hs,hw⟩ := commissioned.mp h
  exact ⟨hc,hs,hw,h₁⟩

theorem rejects {pr : V × V → ℚ} {c : ℚ} (he : outcome g A n pr c=none) :
    ∀ d,g.Job pr A n d → c ≤ d := by
  intro d hd
  obtain ⟨W,⟨hs,hc,hb⟩,hw⟩ := hd
  by_contra! ht
  have he' : W ∈ ((commissions g A n).filter fun K => (∑ e ∈ K,pr e)<c).serial :=
    mem_serial.mpr (mem_filter.mpr ⟨commissioned.mpr ⟨hc,hs,hw⟩,hb.trans_lt ht⟩)
  rw [List.head?_eq_none_iff.mp he] at he';contradiction

end

end R67.Parcel
