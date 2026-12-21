import Word3.ProbeScan

/-! Exact loop accounting for the dictionary scans. Unit events are node
visits, digit tests in grouping, item insertions, group probes and ticket
emissions. Key generation and word-level implementation are separate. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Probe
open Orbit Finset Radix
open scoped Classical

variable {α F D U K Y : Type} {p d : ℕ} [Fact p.Prime]
    [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
    (L : Lanes α (Direct p d) F D Y) (A : Adapter F D U K)
    (τ : Origin d) (g : Name p d)
    (r : Codec (Direct p d × K)) (l : Codec (Entry (Direct p d) F D Y))
    [Fintype U]

def widthWork (a b : ℕ) := 4*a + 4*b + 8

def grouping := (directory r L.right (offerKey L A)).visits +
    (directory l (tickets L g) (storedKey L A g)).visits

def storage := stored (directory r L.right (offerKey L A)).tree +
    stored (directory l (tickets L g) (storedKey L A g)).tree

def walks :=
  (∑ a ∈ requests L g, (path (directory r L.right (offerKey L A)).tree
     (r.value (askKey L A τ g a)) + 1)) +
  scan L A τ g r (fun q => path (directory l (tickets L g) (storedKey L A g)).tree
     (l.value (known L A τ g q)) + 1)

def effort (full : Bool) := grouping L A g r l + walks L A τ g r l +
    if full then expand L A τ g r l (fun _ => 1) else 0

def planned (X Z : ℕ) (U : Type) [Fintype U] {n : ℕ} (g : Binary n) :=
  2 + Z + X * 2^Shifts.weight g * Fintype.card U

omit [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y] [Fact p.Prime] in
theorem ticket_rows (U : Type) [Fintype U] :
    (tickets (U:=U) L g).card = L.left.card * 2^Shifts.weight g * Fintype.card U := by
  rw [tickets,card_product,card_univ,Fintype.card_prod,toggle_count,mul_assoc]

omit [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y] [Fact p.Prime] in
theorem request_rows :
    (requests L g).card = L.target.card * 2^(ell p d-Shifts.weight g) := by
  rw [requests,card_product,card_univ,static_count]

theorem storage_bound :
    storage L A g r l ≤ grouping L A g r l ∧
    grouping L A g r l ≤ widthWork r.width l.width * planned L.left.card L.right.card U g := by
  obtain ⟨hR,hr,_⟩ := build_bound r L.right (offerKey L A)
  obtain ⟨hL,hl,_⟩ := build_bound l (tickets L g) (storedKey L A g)
  refine ⟨Nat.add_le_add hR hL,(Nat.add_le_add hr hl).trans ?_⟩
  rw [ticket_rows]
  unfold widthWork planned
  have h1 : 4*r.width+1 ≤ 4*r.width+4*l.width+8 := by omega
  have h2 : 4*l.width+1 ≤ 4*r.width+4*l.width+8 := by omega
  have hh := Nat.mul_le_mul_right (L.left.card * 2^Shifts.weight g * Fintype.card U) h2
  linarith only [hh,Nat.mul_le_mul_right L.right.card h1,Nat.zero_le r.width,Nat.zero_le l.width]

variable [DecidableEq α] [DecidableEq K] [DecidableEq U]
  [DecidableEq F] [DecidableEq D] [DecidableEq Y]

omit [DecidableEq D] [DecidableEq F] [DecidableEq Y] [DecidableEq U] in
theorem walks_bound : walks L A τ g r l ≤
    widthWork r.width l.width * ((requests L g).card + (hits L A τ g).card) := by
  have hr := (build_bound r L.right (offerKey L A)).2.2
  have hl := (build_bound l (tickets L g) (storedKey L A g)).2.2
  rw [walks,scan_eq,mul_add]
  apply Nat.add_le_add
  · refine (sum_le_card_nsmul _ _ (r.width+1+1) (fun a _ =>
      Nat.add_le_add_right (hr (askKey L A τ g a)) _)).trans ?_
    rw [smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_right _ (by unfold widthWork; omega)
  · refine (sum_le_card_nsmul _ _ (l.width+1+1) (fun q _ =>
      Nat.add_le_add_right (hl (known L A τ g q)) _)).trans ?_
    rw [smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_right _ (by unfold widthWork; omega)

theorem work_bound (full : Bool) :
    effort L A τ g r l full ≤ widthWork r.width l.width *
      (planned L.left.card L.right.card U g +
        (L.target.card * 2^(ell p d-Shifts.weight g) + (hits L A τ g).card)) +
      if full then (returns L A τ g).card else 0 := by
  rw [effort,expand_eq,sum_const_nat (m:=1) (fun _ _ => rfl),mul_one,←request_rows,mul_add]
  exact Nat.add_le_add_right (Nat.add_le_add (storage_bound L A g r l).2
    (walks_bound L A τ g r l)) _

theorem expansion_count :
    effort L A τ g r l true = effort L A τ g r l false + countOnly L A τ g r l := by
  simp only [effort, Bool.false_eq_true,ite_true,ite_false,add_zero,
    expand_eq,count_eq,sum_const,smul_eq_mul,mul_one]

end Word3.Probe
