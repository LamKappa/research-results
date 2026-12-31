import RP.SF165.Stop.Balance

/-! The exact microinterval schedule also protects triples. The C21
comparison needs only the one- and two-point specializations. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

namespace Units

theorem zero_draw :
    measure.eval (fun j => mark (j = none)) = bulk := by
  rw [measure_eval,mark_yes rfl,mul_one]
  simp [mark]

theorem avoid_three (P Q R : Draw → Prop) (hp : P none) (hq : Q none) (hr : R none)
    (he : measure.eval (fun j => mark (P j)) = Cfg.h)
    (hf : measure.eval (fun j => mark (Q j)) = Cfg.h)
    (hg : measure.eval (fun j => mark (R j)) = Cfg.h) :
    (1-Cfg.h)^3 ≤ measure.eval (fun j => mark (¬P j ∧ ¬Q j ∧ ¬R j)) := by
  have hh (j) :
      1 - mark (P j) - mark (Q j) - mark (R j) + 2*mark (j = none) ≤
        mark (¬P j ∧ ¬Q j ∧ ¬R j) := by
    cases j with
    | none => norm_num [mark,hp,hq,hr]
    | some i =>
      by_cases h₁ : P (some i) <;> by_cases h₂ : Q (some i) <;> by_cases h₃ : R (some i) <;>
        norm_num [mark,h₁,h₂,h₃]
  refine le_trans ?_ (measure.mono hh)
  rw [Mean.add,Mean.sub,Mean.sub,Mean.sub,Mean.const,he,hf,hg,Mean.mul,zero_draw]
  norm_num [bulk,Cfg.h]

namespace Auction

theorem Rules.triple {V W : Type} [DecidableEq V] [QCode V] {A : Auction V W}
    {Valid : W → Prop} {c : ℚ} {x y z : V} (h : A.Rules Valid c)
    (hx : x ∈ A.keys) (hy : y ∈ A.keys) (hz : z ∈ A.keys) :
    (1-Cfg.h)^3 ≤ measure.eval (fun j =>
      mark (x ∉ A.touched j ∧ y ∉ A.touched j ∧ z ∉ A.touched j)) := by
  apply avoid_three _ _ _ _ _ _ (h.marginal hx) (h.marginal hy) (h.marginal hz)
  · rw [h.cover_all]; exact hx
  · rw [h.cover_all]; exact hy
  rw [h.cover_all]; exact hz

end Auction
end Units

namespace Domain
open R65.Stop.Units

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] [QCode E] {d : Domain V E D} {k : ℕ}

theorem triple_step (hd : d.Ok) (hk : Band.Enough Band.shifts k)
    (t : ℕ) (r : d.Trial) (x y z : V) :
    let A := flow hd hk
    (1-Cfg.h)^3 * mark (x ∈ A.fresh r ∧ y ∈ A.fresh r ∧ z ∈ A.fresh r) ≤
      (A.step t r).eval (fun s => mark (x ∈ A.fresh s ∧ y ∈ A.fresh s ∧ z ∈ A.fresh s)) := by
  change (1-Cfg.h)^3 * mark (x ∈ d.fresh r.val ∧ y ∈ d.fresh r.val ∧ z ∈ d.fresh r.val) ≤
    measure.eval (fun j => mark (x ∈ d.fresh (d.next k t r.val j) ∧
      y ∈ d.fresh (d.next k t r.val j) ∧ z ∈ d.fresh (d.next k t r.val j)))
  by_cases h : x ∈ d.fresh r.val ∧ y ∈ d.fresh r.val ∧ z ∈ d.fresh r.val
  · rw [mark_yes h,mul_one]
    simp only [next,fresh_next,mem_sdiff,h.1,h.2.1,h.2.2,true_and]
    exact (offers hd r.property hk t).triple (mem_union_right _ h.1)
      (mem_union_right _ h.2.1) (mem_union_right _ h.2.2)
  rw [mark_no h,mul_zero]
  exact measure.lower fun _ => mark_nn _

theorem triple (hd : d.Ok) (hk : Band.Enough Band.shifts k)
    (t n : ℕ) (r : d.Trial) (x y z : V) :
    let A := flow hd hk
    (Clock.z n)^3 * mark (x ∈ A.fresh r ∧ y ∈ A.fresh r ∧ z ∈ A.fresh r) ≤
      (A.run t n r).eval (fun s => mark (x ∈ A.fresh s ∧ y ∈ A.fresh s ∧ z ∈ A.fresh s)) := by
  intro A
  induction n with
  | zero => rw [Flow.zero,Clock.z_start,one_pow,one_mul]
  | succ n ih =>
    rw [Flow.last,Clock.z_succ,mul_pow,mul_comm ((Clock.z n)^3),mul_assoc]
    have h₀ : 0 ≤ (1-Cfg.h)^3 := pow_nonneg (sub_nonneg.mpr Cfg.h_small.le) _
    exact (mul_le_mul_of_nonneg_left ih h₀).trans
      (((A.run t n r).mul _ _).symm.trans_le ((A.run t n r).mono fun s =>
        triple_step hd hk _ s x y z))

end Domain

end
end R65.Stop
