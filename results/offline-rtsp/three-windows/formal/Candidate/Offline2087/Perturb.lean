import Candidate.Offline2087.Digits
import Candidate.Offline2087.Dual
import Candidate.Offline2087.Fragments

namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Payment Quota
variable {E : Type} {r : Nat}

theorem paid_unit (l : List E) (x : E → Rat) (D : Rat) (max : ∀ e ∈ l, x e ≤ D)
    (pos : ∃ e ∈ l, 0 < x e) : 1 ≤ (Flow.common x l:Rat)*D := by
  obtain ⟨e,m,h⟩ := pos
  have a : 0 < (Flow.common x l:Rat) := Rat.natCast_pos.mpr (Flow.common_positive ..)
  obtain ⟨z,p⟩ := Flow.scaled_entry x m
  have b := Rat.mul_pos a h
  rw [p] at b
  have k : 0<z := Rat.intCast_pos.mp b
  have u := Rat.intCast_le_intCast.mpr (show (1:Int) ≤ z by omega)
  rw [Rat.intCast_one,←p] at u
  exact Rat.le_trans u (Rat.mul_le_mul_of_nonneg_left (max e m) (Rat.le_of_lt a))

variable [DecidableEq E]

theorem toll (l : List E) (x : E → Rat) (rp : 0<r)
    {D : Rat} (min : 1 ≤ (Flow.common x l:Rat)*D) {e : E} (m : e ∈ l) :
    0 < perturb l x r e-x e ∧ (perturb l x r e-x e)*(r:Rat) ≤ D := by
  have p := radix_positive l x rp
  have d := perturbed_cost l x rp e
  have k : 0 < column l r e := Rat.natCast_pos.mpr (Nat.pow_pos rp)
  have t : r^(l.idxOf e)*r ≤ r^l.length := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right rp (List.idxOf_lt_length_of_mem m)
  have y := Rat.natCast_le_natCast.mpr t
  rw [Rat.natCast_mul] at y
  have u := Rat.mul_le_mul_of_nonneg_right min (Rat.natCast_nonneg (a:=r^l.length))
  constructor
  · apply (Rat.mul_lt_mul_right p).mp
    rw [d,Rat.zero_mul];exact k
  · apply Rat.le_of_mul_le_mul_right _ p
    have h := congrArg (fun t => t * (r:Rat)) d
    unfold column denominator at h
    unfold denominator
    rw [Rat.natCast_mul (Flow.common x l)] at h ⊢
    grind

theorem integral (l : List E) (x : E → Rat) (rp : 0 < r) {e : E} (m : e ∈ l) :
    ∃ z : Int, (denominator l x r:Rat)*perturb l x r e=(z:Rat) := by
  obtain ⟨z,k⟩ := Flow.scaled_entry x m
  have t := perturbed_cost l x rp e
  refine ⟨((r^l.length:Nat):Int)*z+((r^l.idxOf e:Nat):Int),?_⟩
  rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,←k]
  unfold denominator at *
  unfold column at t
  rw [Rat.natCast_mul] at t ⊢
  grind

variable {V : Type} [DecidableEq V] {vs : List V}
def traffic (F : Fund V) := sumOn F Prod.snd

structure Perturbation (d : Space V) (c : Edge V → Rat) (F : Fund V) (D : Rat) : Prop where
  strict : ∀ e, fare d e < c e
  diameter : ∀ e, c e ≤ 2*D
  invoice : fundCost F c ≤ price d F+D

omit [DecidableEq V] in
theorem increasing {d : Space V} {c : Edge V → Rat} {F : Fund V} {D : Rat}
    (t : Perturbation d c F D) : ∀ e, 0 < c e := by
  intro e;have := d.pos e.1 e.2;have h := t.strict e;unfold fare at h;grind

omit [DecidableEq V] in
theorem aggregate (d : Space V) (F : Fund V) (p : funded F)
    {D : Rat} (D0 : 0 ≤ D) {R : Rat} (q : 0<R)
    (width : traffic F ≤ R) {x : Edge V → Rat}
    (small : ∀ e, (x e-fare d e)*R ≤ D) :
    fundCost F x ≤ price d F+D := by
  have z (a : Atom V) (m : a ∈ F) :
      a.2*x a.1*R ≤ a.2*fare d a.1*R + a.2*D := by
    have := Rat.mul_le_mul_of_nonneg_left (small a.1) (p a m)
    grind
  have v := sumOn_mono F z
  rw [sumOn_add,sum_scale,sum_scale,sum_scale] at v
  have a := Rat.mul_le_mul_of_nonneg_right width D0
  apply Rat.le_of_mul_le_mul_right _ q
  unfold fundCost Payment.price
  unfold traffic at a
  grind

theorem perturbation (d : Space V) (F : Fund V) (p : funded F)
    (all : ∀ v, v ∈ vs) {D : Rat} (bound : Diameter d D) (pos : ∃ u v, 0 < d.d u v)
    (rp : 0 < r) (big : traffic F ≤ (r:Rat)) :
    Perturbation d (perturb (complete vs) (fare d) r) F D := by
  let l := complete vs
  obtain ⟨u,v,k⟩ := pos
  have loc (e : Edge V) : e ∈ l := in_complete.mpr ⟨all _,all _⟩
  have m := paid_unit l (fare d) D (fun e _ => bound ..) ⟨(u,v),loc _,k⟩
  have h (e : Edge V) := toll l (fare d) rp m (loc e)
  have n : 0 ≤ D := Rat.le_trans (d.pos u v) (bound ..)
  refine ⟨fun e => by have := (h e).1;unfold l at *;grind,?_,
    aggregate d F p n (Rat.natCast_pos.mpr rp) big (fun e => (h e).2)⟩
  intro e
  obtain ⟨a,b⟩ := h e
  have z : (1:Rat) ≤ r := by
    have := Rat.natCast_le_natCast.mpr (show (1:Nat) ≤ r from rp)
    rwa [Rat.natCast_ofNat] at this
  have t := Rat.mul_le_mul_of_nonneg_left z (Rat.le_of_lt a)
  have y : fare d e ≤ D := bound ..
  unfold l at *;grind
end Offline2087.Growth
