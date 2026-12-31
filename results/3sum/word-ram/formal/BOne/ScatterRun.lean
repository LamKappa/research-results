import BOne.ScatterStep

/-! In-place aggregation with a variable number of contributions
and a variable clock at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

namespace Deposit
open Iter
variable {u : (x : X) → Fin (N x) → Fin (M x) → ℤ}
    {fee : (x : X) → Fin (N x) → ℕ}

def feeSum {N : X → ℕ} (fee : (x : X) → Fin (N x) → ℕ) (x : X) :=
  ∑ i, (fee x i + 1)

theorem run (g : Fill.Free C B (band M S))
    (room : ∀ {x D m}, C.ready x D m → C.first+2 ≤ C.fence x)
    (jobs : Jobs C S fee u) (n : NatFast C N) (b : NatFast C B) (ma : Small C a) :
    Does (holding C B a) (feeSum fee) (Done C B (band M S) (plus a (total u))) := by
  have step := advance g room jobs n b ma
  have p := (loop g a u).run (cost:=chargeFor fee) ((forget _ _ _).nat n) step
  have e : Iter.first N (previous a u) = a := by
    funext x j
    simp only [first,previous,later_zero,add_zero]
  have t : (fun x => Tour.volume (chargeFor fee x) (N x)) = feeSum fee := by
    funext x
    unfold Tour.volume feeSum
    rw [←Fin.sum_univ_eq_sum_range]
    simp_rw [chargeAt]
  change Does (holding C B (Iter.first N (previous a u))) _
    (fun x D m => State C B S (previous a u) x D m 0) at p
  rw [e,t] at p
  apply p.imp
  intro x D m y _ r
  refine ⟨r.data,r.frame,?_⟩
  intro i
  exact (r.table i).trans (by simp [previous,plus,total,later])

theorem liftBand (k : ℕ)
    (h : Does (holding (enough C k) B a) T (Done (enough C k) B S f)) :
    Does (holding C B a) T (Done C B S f) := by
  have e : Embeds (enough (holding C B a) k) (holding (enough C k) B a) id :=
    ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩
  apply Arrays.enlarge (k:=k)
  exact (h.extend e).imp fun _ q => ⟨q.1.1,q.2⟩

theorem Jobs.sum (jobs : Jobs C S fee u) (n : NatFast C N) :
    Adds C S (feeSum fee) (total u) := by
  refine ⟨(jobs.modest n).sum n,?_⟩
  intro Y E π e b hb g start sm
  have l := prev E (E.first+2)
  have j := e.chain l
  have q : Jobs (enough E (E.first+2)) (S ∘ π) (N:=N ∘ π) (M:=M ∘ π)
      (fun y => fee (π y)) (fun y => u (π y)) :=
    fun ⦃_ _ _⦄ z => jobs (j.chain z)
  exact liftBand (E.first+2) (run (enough_free g _) (fun h => h.2) q (j.nat n) (l.nat hb) sm)

end Deposit
end BOne.Arrays
