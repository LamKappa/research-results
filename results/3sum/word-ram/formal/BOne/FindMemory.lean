import BOne.FindRows

/- Adapted from Word3/ResolveMemory.lean in W1 for the B1 integer design. -/

/-! Read four words in an arbitrary nested scalar context. Positivity
of the stored count, independent of the signed weight, selects a witness. -/
set_option autoImplicit false
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {X : Type} {C : Context X} {B N : X → ℕ} {f : (x : X) → Fin (N x) → Summary}
    {j : (x : X) → Fin (N x)} {w : ℕ}

private theorem checked {s : X → Summary} (hc : Fast C (fun x => (s x).total.1))
    (h : ∀ x, (s x).hit.isSome = true ↔ 0 < (s x).total.1) :
    Fast C (fun x => ((s x).hit.isSome.toNat : ℤ)) := by
  apply Fast.change ((Fast.const C 0).lt hc)
  intro x
  simp only [boolNat,←h x]
  cases (s x).hit <;> simp

theorem Quick.of_rows
    (site : NatFast C B) (index : NatFast C (fun x => (j x).val))
    (bound : ∀ x, (f x (j x)).total.1.natAbs ≤ (C.n x + 2)^degree w ∧
      (f x (j x)).total.2.natAbs ≤ (C.n x + 2)^degree w)
    (refs : ∀ x k, (ref (f x (j x)) k).natAbs ≤ C.n x)
    (ok : ∀ x, (f x (j x)).hit.isSome = true ↔ 0 < (f x (j x)).total.1)
    (read : ∀ {x D r}, C.ready x D r → B x + 4*N x ≤ D.words ∧ Rows (f x) (B x) r) :
    Quick C (fun x => f x (j x)) := by
  have address := site.add ((NatFast.const C 4).mul index)
  have last {x D r} (h : C.ready x D r) : B x + 4*(j x).val + 3 < D.words := by
    have := (read h).1
    omega
  have count : Fast C (fun x => (f x (j x)).total.1) := by
    apply Fast.load address _ ⟨degree w,fun x => (bound x).1⟩
    intro x D r h
    exact ⟨by have := last h;omega,((read h).2.data (j x)).1⟩
  refine ⟨count,?_,checked (s:=fun x => f x (j x)) count ok,?_⟩
  · apply Fast.load (address.add (NatFast.const _ 1)) _ ⟨degree w,fun x => (bound x).2⟩
    intro x D r h
    exact ⟨by have := last h;omega,((read h).2.data (j x)).2.1⟩
  intro k
  have h₀ : Bound C.n (fun x => (ref (f x (j x)) k).natAbs) :=
    ⟨1,fun x => (refs x k).trans (by rw [Nat.pow_one];omega)⟩
  cases k with
  | false =>
    apply Fast.load (address.add (NatFast.const _ 2)) _ h₀
    intro x D r h
    exact ⟨by have := last h;omega,((read h).2.data (j x)).2.2.1⟩
  | true =>
    apply Fast.load (address.add (NatFast.const _ 3)) _ h₀
    intro x D r h
    exact ⟨last h,((read h).2.data (j x)).2.2.2⟩

end BOne.Resolve
