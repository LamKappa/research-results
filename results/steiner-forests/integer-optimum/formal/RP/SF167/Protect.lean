import RP.SF167.GuardMonotone
namespace R67.Guard
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
  [DecidableEq D] {g : Net V E D} {P F : Finset E} {v : E → Mask D} {r : E} {a b : D}

def isolates (F : Finset E) (v : E → Mask D) (h x : Mask D) (S : Finset D) :=
  ∀ i ∈ F, ∀ j ∈ F, v i + v j = h → agrees S (v i) x → v i = x

omit [DecidableEq D] [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem counterpart {x y h x' y' : Mask D} (he : x+y=h) (he' : x'+y'=h) {S : Finset D}
    (h₁ : agrees S x' x) : agrees S y' y := by
  intro d hd
  have h := congrFun (he'.trans he.symm) d
  rw [Pi.add_apply,Pi.add_apply,h₁ d hd] at h
  exact add_left_cancel h

variable (hm : g.Minimal P F) (hr : g.Routing P F v) (ht : r ∈ F)
include hm hr ht

theorem orient {x y : Mask D} (he : x+y=v r) (hx : x a ≠ 0) (hy : y b ≠ 0)
    (ha : v r a ≠ 0) :
    ∃ S : Finset D, S.card ≤ 18 ∧ isolates F v (v r) x S ∧ isolates F v (v r) y S := by
  obtain ⟨A,hA,hu⟩ := eight_groups hm hr ht ha b x
  let S := insert a (insert b A)
  have hs : isolates F v (v r) x S := by
    intro i hi j hj hp he'
    have h₂ := counterpart he hp he'
    have ha' : v i a ≠ 0 := by rw [he' a (mem_insert_self ..)];exact hx
    have hb' : v j b ≠ 0 := by rw [h₂ b (mem_insert_of_mem (mem_insert_self ..))];exact hy
    exact hu (i,j) ⟨hi,hj,hp,ha',hb'⟩ (restrict he' ((subset_insert _ _).trans (subset_insert _ _)))
  refine ⟨S,?_,hs,?_⟩
  · have h₁ := card_insert_le a (insert b A)
    have h₂ := card_insert_le b A
    unfold S
    omega
  intro i hi j hj hp he'
  have hh := (add_comm _ _).trans hp
  have hv := hs j hj i hi hh (counterpart ((add_comm _ _).trans he) hp he')
  rw [hv] at hh
  exact add_left_cancel (hh.trans he.symm)

theorem eighteen {x y : Mask D} (he : x+y=v r) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ S : Finset D, S.card ≤ 18 ∧ isolates F v (v r) x S ∧ isolates F v (v r) y S := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (g.min_used hm hr ht)
  change v r a ≠ 0 at ha
  by_cases hu : x a = 0
  · have hv : y a ≠ 0 := by
      have ht := congrFun he a
      rw [Pi.add_apply,hu,zero_add] at ht
      exact ht.symm ▸ ha
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hx
    obtain ⟨S,hS,h₁,h₂⟩ := orient hm hr ht ((add_comm ..).trans he) hv hb ha
    exact ⟨S,hS,h₂,h₁⟩
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  exact orient hm hr ht he hu hb ha

/-- One simultaneous guard set for any finite list of requested pairs.
The list can already be a union over the possible choices of leading names. -/
theorem protect (S : Finset (Mask D)) (hs : ∀ x ∈ S, x ≠ 0 ∧ x ≠ v r)
    (Q : Finset D) :
    ∃ R : Finset D, Q ⊆ R ∧ R.card ≤ Q.card + 18*S.card ∧
      ∀ x ∈ S, isolates F v (v r) x R ∧ isolates F v (v r) (v r-x) R := by
  let C := fun (x : ↥S) (A : Finset D) =>
    isolates F v (v r) x.val A ∧ isolates F v (v r) (v r-x.val) A
  have hu : ∀ x : ↥S, ∃ A, A.card ≤ 18 ∧ C x A := fun x =>
    eighteen hm hr ht (show x.val+(v r-x.val)=v r by rw [add_comm,sub_add_cancel])
      (hs x x.property).1 (sub_ne_zero.mpr (Ne.symm (hs x x.property).2))
  obtain ⟨U,hU,hp⟩ := combine C _ hu
  rw [Fintype.card_coe,mul_comm] at hU
  refine ⟨Q ∪ U,subset_union_left,(card_union_le ..).trans (Nat.add_le_add_left hU _),?_⟩
  intro x hx
  obtain ⟨R,hR,h₁,h₂⟩ := hp ⟨x,hx⟩
  have hl : R ⊆ Q ∪ U := hR.trans subset_union_right
  exact ⟨fun i hi j hj he h => h₁ i hi j hj he (restrict h hl),
    fun i hi j hj he h => h₂ i hi j hj he (restrict h hl)⟩

end
end R67.Guard
