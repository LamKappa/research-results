import RP.SF167.TimeItinerary
namespace Tempo.Rebate
open QCode R67 R67.Net Finset
variable {V E D : Type} [Fintype V] [DecidableEq V] [QCode V] [QCode E]
    [DecidableEq E] {g : Net V E D} {P F : Finset E} {S A : Finset V}
    {d : Chart} {m : Scale} {p : V → ℚ} {w : E → ℚ} {a b : V} {k n : ℕ}

open R67.Split R67.Split.Calc Function
noncomputable section
open scoped Classical
variable {key : E → Finset V}


abbrev ListState (V E : Type) := (Finset E × Finset V) × (V → ℚ) × (E → ℚ)
abbrev PaidState (V : Type) := Finset V × (V → ℚ)
variable {z : ListState V E} {l : List (ListState V E)}

def keys (key : E → Finset V) (z : ListState V E) := edgeKeys key z.1.1 z.1.2
def chargeAt (key : E → Finset V) (a : V) (z : ListState V E) :=
  nextPrice z.1.2 (keys key z) z.2.1 z.2.2 a
def slide (key : E → Finset V) (a : V) (z : ListState V E) : ListState V E :=
  let t := chargeAt key a z
  let w' := cutPrice z.2.2 t (keys key z)
  let p' := dropAll z.2.1 t
  ((live z.1.1 w',live z.1.2 p'),p',w')

def clear (V : Type) : PaidState V := (∅,fun _ => 0)
def reverseOne (key : E → Finset V) (a : V) (z : ListState V E)
    (y : PaidState V) : PaidState V :=
  if a ∈ z.1.2 then
    let Y := winners key z.1.1 z.1.2 y.1
    (Y,award Y (chargeAt key a z) y.2)
  else clear V

omit [Fintype V] in
theorem fold_eq (key : E → Finset V) (a : V) (n : ℕ) (z : ListState V E) :
    (trail (slide key a) n z).foldr (reverseOne key a) (clear V) =
      issue key a n z.1.1 z.1.2 z.2.1 z.2.2 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [trail,List.foldr_cons,ih,reverseOne,issue];rfl

def controlled (d : Chart) (m : Scale) (z : ListState V E) :=
  (True ∧ True) ∧ (∀ a,d.accepts m (z.2.1 a)) ∧ ∀ i,d.accepts m (z.2.2 i)

omit [Fintype V] [QCode V] in
theorem fee (h : controlled d m z) (key : E → Finset V) (a : V) :
    d.accepts m (chargeAt key a z) := by
  have ht : chargeAt key a z ∈
      insert (z.2.1 a) (z.1.2.image z.2.1 ∪ (keys key z).image z.2.2) := min'_mem _ (insert_nonempty ..)
  rcases mem_insert.mp ht with ht|ht
  · rw [ht];exact h.2.1 _
  rcases mem_union.mp ht with he|he
  · obtain ⟨v,_,hv⟩ := mem_image.mp he
    rw [← hv];exact h.2.1 _
  obtain ⟨i,_,hi⟩ := mem_image.mp he
  rw [← hi];exact h.2.2 _

omit [Fintype V] [QCode V] in
theorem slides (h : controlled d m z) (key : E → Finset V) (a : V) (he : k≤n) :
    controlled (d.grow n) m ((slide key a)^[k] z) := by
  suffices hu : controlled (d.grow k) m ((slide key a)^[k] z) from
    ⟨hu.1,fun v => (hu.2.1 v).weaken he,fun i => (hu.2.2 i).weaken he⟩
  clear he
  induction k with
  | zero => exact ⟨h.1,fun v => (h.2.1 v).base,fun i => (h.2.2 i).base⟩
  | succ k ih =>
    rw [iterate_succ_apply']
    have hm := fee ih key a
    refine ⟨⟨trivial,trivial⟩,fun v => (ih.2.1 v).difference hm,?_⟩
    intro i
    dsimp only [slide,cutPrice]
    apply (ih.2.2 i).difference
    split
    · exact hm
    exact Chart.zero _ _

omit [Fintype V] in
theorem award_size (key : E → Finset V) (a : V)
    (he : ∀ z ∈ l,d.accepts m (chargeAt key a z)) (v : V) :
    d.covers m l.length ((l.foldr (reverseOne key a) (clear V)).2 v) := by
  induction l with
  | nil => exact Chart.covers.zero _ _ _
  | cons z l ih =>
    rw [List.foldr_cons,List.length_cons,reverseOne]
    split
    · dsimp only [award]
      refine (ih (fun _ hh => he _ (List.mem_cons_of_mem _ hh))).add ?_
      split
      · exact (he _ List.mem_cons_self).one
      exact Chart.covers.zero _ _ _
    exact Chart.covers.zero _ _ _
end
end Tempo.Rebate
