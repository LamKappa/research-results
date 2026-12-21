import Word3.LinkGate

/-! The implemented ordinal order can be compared with the order in
adjust by an additive array invariant. -/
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
namespace Panel
variable (P : Panel α b) (hb : 0 < b.batches) {j : ℕ} (hj : j ≤ P.len)
    (fa fb : α → ℤ) (δ : ℕ)

omit [Fact p.Prime] in
theorem positions {M : Type} [AddCommMonoid M] (f : Name p P.d → P.tag → M) :
    Host.sumN (P.extent j)
      (fun i => let u := ordinal (b:=b) hb P.d P.a hj i; f u.1 u.2) =
      ∑ g ∈ Probe.moves hj, ∑ t : P.tag, f g t := by
  have p0 := all_index (b:=b) (a:=P.a) hb hj
  have q := (p0.map (fun u => f u.1 u.2)).sum_eq
  rw [List.map_map,←List.sum_toFinset _ (nodup_toList _),toList_toFinset,
    sum_product,←P.extent_eq hj] at q
  exact q

def delta (i : ℕ) : State P.Cell :=
  let u := ordinal (b:=b) hb P.d P.a hj i
  (δ * (P.atOrdinal hb hj i).count,fun a => -tap b P.R u.1 P.L fa fb u.2 a)

def result (v : P.Cell → ℤ) : P.Cell → ℤ :=
  adjust b P.R P.L P.rightCodec P.leftCodec fa fb hj v

theorem delta_eq (i : ℕ) (v : State P.Cell) :
    v + P.delta hb hj fa fb δ i =
      (v.1 + δ * (P.atOrdinal hb hj i).count,
        (P.atOrdinal hb hj i).correct fa fb v.2) := by
  refine Prod.ext rfl ?_
  funext a
  exact (onePass_at b P.R _ P.L P.rightCodec P.leftCodec fa fb _ _ _).symm

theorem result_eq (v : State P.Cell) :
    v + Host.sumN (P.extent j) (P.delta hb hj fa fb δ) =
      (v.1 + δ * P.amount hj,P.result hj fa fb v.2) := by
  apply Prod.ext
  · have h : ∀ ys : List ℕ, ((ys.map (P.delta hb hj fa fb δ)).sum).1 =
        δ * (ys.map (fun i => (P.atOrdinal hb hj i).count)).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons i ys ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Prod.fst_add,ih,mul_add]
        rfl
    rw [Prod.fst_add,Host.sumN,h,P.amount_eq hb hj]
  · funext a
    let f := fun g s => -tap b P.R g P.L fa fb s a
    have h : ∀ ys : List ℕ, ((ys.map (P.delta hb hj fa fb δ)).sum).2 a =
        (ys.map (fun i => let u := ordinal (b:=b) hb P.d P.a hj i; f u.1 u.2)).sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons i ys ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Prod.snd_add,Pi.add_apply,ih]
        rfl
    simp only [Prod.snd_add,Pi.add_apply,result,adjust_at]
    rw [Host.sumN,h]
    have e := P.positions hb hj f
    rw [Host.sumN] at e
    rw [e,sub_eq_add_neg]
    simp only [f,sum_neg_distrib,correction]

end Panel
end Word3.Probe.Link
