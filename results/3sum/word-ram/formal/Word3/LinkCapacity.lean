import Word3.LinkOpen
import Word3.ProbeInitial

/-! A separate polynomial word bound for all rejected as well as all
accepted trials. This estimate uses products of the full list lengths
and never assumes that a trial has passed a score threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}
variable {P : X → Panel α b} {Y : Type} {E : Context Y} {π : Y → X}

namespace Panel
variable (q : Panel α b)

def perPass := q.L.target.card * 2^q.len * q.L.right.card *
    (q.L.left.card * 2^(q.len+313664*k*q.a))

def envelope := (q.len+1)*(2^q.len*(q.phases*q.perPass)*2^q.len)

theorem crude (v : Name p q.d) (s : q.tag) : (q.piece v s).count ≤ q.perPass := by
  let A := adapter p b s.2.1 q.R v s.2.2
  have e := tickets_max b q.R v s.2.2 q.L
  rw [Fintype.card_fin] at e
  have h1 : (hits q.L A s.1 v).card ≤
      q.L.target.card * 2^q.len * q.L.right.card := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_product,request_rows]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  change (returns q.L A s.1 v).card ≤ _
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul h1 e

theorem crude_level {j : ℕ} (hj : j ≤ q.len) :
    q.amount hj ≤ 2^q.len*(q.phases*q.perPass) := by
  have he (v : Name p q.d) (_ : v ∈ Probe.moves hj) :
      (∑ t : q.tag, readPass b q.R v q.L q.rightCodec q.leftCodec t) ≤ q.phases*q.perPass := by
    have h0 := sum_le_card_nsmul (univ : Finset q.tag)
      (readPass b q.R v q.L q.rightCodec q.leftCodec) q.perPass
      (fun t _ => (readPass_exact _ _ _ _ _ _ _).le.trans (q.crude v t))
    rw [smul_eq_mul,card_univ] at h0
    exact h0
  have h := sum_le_card_nsmul _ _ _ he
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _
    ((by have := moves_count hj;omega : (Probe.moves hj).card ≤ 2^j).trans
      (Nat.pow_le_pow_right (by decide) hj)))

theorem total_bound : q.value ≤ q.envelope := by
  have h := sum_le_card_nsmul (univ : Finset (Fin (q.len+1))) (Host.countLine q)
    (2^q.len*(q.phases*q.perPass)*2^q.len) (fun j _ =>
      Nat.mul_le_mul (q.crude_level (Nat.le_of_lt_succ j.isLt))
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  rw [smul_eq_mul,card_univ,Fintype.card_fin] at h
  exact h

end Panel

omit [Fact (Nat.Prime p)] in
theorem Source.envelope (h : Source C P) :
    Bound C.n (fun x => (P x).envelope) := by
  have pow := h.len.short.pow 2
  have a := h.left.count.word
  have b := h.right.count.word
  have c := h.target.count.word
  have k' := (h.len.short.add (h.a.short.left (313664*k))).pow 2
  have e := ((c.mul pow).mul b).mul (a.mul k')
  exact (h.len.read.word.add (Bound.const _ 1)).mul ((pow.mul (h.phases.word.mul e)).mul pow)

theorem Source.cap (h : Source C P) :
    ∃ a, ∀ x w, (C.n x+2)^a ≤ w → Host.Cap (P x) w := by
  obtain ⟨u,h₁⟩ := h.envelope
  obtain ⟨v,h₂⟩ := (h.len.short.add (LogCount.constant C.n 1)).pow 2
  obtain ⟨l,h₃⟩ := h.phases.word
  obtain ⟨k,h₄⟩ := (h.len.short.pow 2).mul h.phases.word
  refine ⟨u+v+l+k,fun x w hw => ?_⟩
  have a {i : ℕ} (hi : i ≤ u+v+l+k) := (raised (size_two (C.n x)) hi).trans hw
  exact ⟨(P x).total_bound.trans ((h₁ x).trans (a (by omega))),
    (h₂ x).trans (a (by omega)),(h₃ x).trans (a (by omega)),
    fun j hj => (Nat.mul_le_mul_right _
      ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hj))).trans
      ((h₄ x).trans (a (by omega)))⟩

end Word3.Probe.Link
