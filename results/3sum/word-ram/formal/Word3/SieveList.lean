import Word3.SourceIndex

/-! Stable filtering by the original index. Each step tentatively
writes the current index, committing it only on a positive test. -/
set_option autoImplicit false
namespace Word3.Sieve
open Ram
variable {X : Type} {C : Context X} {N c B : X → ℕ} {x : X} {D : Device}
  {m y u : Store} {s i r : ℕ} {P : (x : X) → Fin (N x) → Bool}

def initial (p : Fin s → Bool) (i : ℕ) :=
  ((List.finRange s).take (s-i)).filter p

def item (i : Fin s) : Fin s := ⟨s-(i.val+1),by omega⟩

theorem initial_nil (p : Fin s → Bool) : initial p s = [] := by simp [initial]

theorem initial_all (p : Fin s → Bool) :
    initial p 0 = (List.finRange s).filter p := by
  rw [initial,Nat.sub_zero,List.take_of_length_le (by simp : (List.finRange s).length ≤ s)]

theorem initial_size (p : Fin s → Bool) (i : ℕ) :
    (initial p i).length ≤ s-i :=
  (List.length_filter_le ..).trans (by simp)

theorem initial_step (p : Fin s → Bool) (i : Fin s) :
    initial p i.val = initial p (i.val+1) ++ (if p (item i) then [item i] else []) := by
  unfold initial
  rw [show s-i.val = s-(i.val+1)+1 by omega,
    List.take_succ_eq_append_getElem (by rw [List.length_finRange];have := i.isLt;omega : s-(i.val+1) < (List.finRange s).length),List.filter_append]
  simp only [List.getElem_finRange,List.filter_cons,List.filter_nil,item]
  rfl

def At (m : Store) (r : ℕ) (js : List (Fin s)) :=
  ∀ i, ∀ h : i < js.length, m (r+i) = (js[i].val:ℤ)

theorem At.write {us : List (Fin s)} (h : At m r us)
    (e : ∀ i < us.length, u (r+i) = m (r+i)) :
    At u r us := fun i hi => (e i hi).trans (h i hi)

theorem At.push {us : List (Fin s)} (h : At m r us)
    {j : Fin s} (e : m (r+us.length) = (j.val:ℤ)) : At m r (us++[j]) := by
  intro i hi
  by_cases t : i < us.length
  · rw [List.getElem_append_left t];exact h _ _
  · simp only [List.length_append,List.length_cons,List.length_nil] at hi
    have : i = us.length := by omega
    subst i
    simpa using e

structure Layout (C : Context X) (N c B : X → ℕ) : Prop where
  n : NatFast C N
  count : NatFast C c
  base : NatFast C B
  lower : ∀ {x D m}, C.ready x D m → C.fence x ≤ c x
  split : ∀ x, c x < B x
  high : ∀ {x D m}, C.ready x D m → B x+N x ≤ D.words
  stable : ∀ {x D m y}, C.ready x D m →
    (∀ j, j ≠ c x → j < B x ∨ B x+N x ≤ j → y j=m j) → C.ready x D y

def Guard (C : Context X) (N c B : X → ℕ) (x : X) (m u : Store) :=
  ∀ j, j < C.first ∨ C.fence x ≤ j → j ≠ c x → j < B x ∨ B x+N x ≤ j → u j = m j

structure State (C : Context X) (c B : X → ℕ) {N : X → ℕ} (P : (x : X) → Fin (N x) → Bool)
    (x : X) (D : Device) (m : Store) (i : ℕ) (y : Store) : Prop where
  ready : C.ready x D y
  frame : Guard C N c B x m y
  cursor : y (c x) = (initial (P x) i).length
  list : At y (B x) (initial (P x) i)

end Word3.Sieve
