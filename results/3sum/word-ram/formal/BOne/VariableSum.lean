import BOne.OneWord
import Mathlib.Algebra.BigOperators.Fin

/-! Uniform loop bodies with data-dependent payment. This
construction uses the sum of the costs of the actual bodies. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace BOne.Arrays
open Word3 Word3.Ram Word3.Ram.Counter Finset
variable {X : Type} {C : Context X} {N M S : X → ℕ}
  {T : (x : X) → Fin (N x) → ℕ}
  {f : (x : X) → Fin (N x) → Fin (M x) → ℤ}

def Various (C : Context X) (S : X → ℕ) {N M : X → ℕ}
    (T : (x : X) → Fin (N x) → ℕ) (f : (x : X) → Fin (N x) → Fin (M x) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      Paid E (S ∘ π) (fun y => T (π y) (j y)) (M:=M ∘ π) (fun y => f (π y) (j y))

theorem Various.word (h : Various C S T f) (n : NatFast C N) : Modest C f := by
  let V := fun (_ : X) (_ : ℕ) => (0:ℤ)
  obtain ⟨k,hk⟩ := (h (down C N V C.first le_rfl) Sigma.snd
    (index n.word V C.first le_rfl)).word
  exact ⟨k,fun x i j => hk ⟨x,i⟩ j⟩

def chargeFor {N : X → ℕ} (T : (x : X) → Fin (N x) → ℕ) (x : X) (i : ℕ) :=
  if p : i < N x then T x ⟨i,p⟩ else 0

theorem chargeAt (T : (x : X) → Fin (N x) → ℕ) (x : X) (i : Fin (N x)) :
    chargeFor T x i.val = T x i := by simp [chargeFor]

theorem Various.step (h : Various C S T f) (hm : NatFast C M) :
    Iter.Step C N (Iter.area M S) (fun x i => chargeFor T x i+M x) (later f) := by
  intro Y E π e i hi old
  have r := h e i hi
  have p : Paid E (S ∘ π) (fun y => chargeFor T (π y) (i y).val)
      (M:=M ∘ π) (fun y => f (π y) (i y)) := by
    simp_rw [chargeAt]
    exact r
  have z : Paid E (Iter.area M S ∘ π) (fun y => chargeFor T (π y) (i y).val+M (π y))
      (M:=M ∘ π) (fun y => later f (π y) (i y).val) := by
    refine p.map (e.nat hm) ?_
    intro Z H ρ k new R A σ b j hj
    exact ((new b j hj).add (old (k.chain b) j hj)).change fun x =>
      (later_add f (π (ρ (σ x))) (i (ρ (σ x))) (j x)).symm
  exact z.code

def variablePrice (M : X → ℕ) {N : X → ℕ} (T : (x : X) → Fin (N x) → ℕ) (x : X) :=
  M x + ∑ i, (T x i + M x + M x + 1)

theorem Various.sum (h : Various C S T f) (hn : NatFast C N) (hm : NatFast C M) :
    Paid C (sumSpace M S) (variablePrice M T) (total f) := by
  have sm := h.word hn
  have start : Can C (sumSpace M S) M (Iter.first N (later f)) := by
    refine Can.enlarge (U:=sumSpace M S) (S:=M) (T:=M) ?_
      (fun _ => Nat.le_add_right ..) (fun _ => le_rfl)
    refine pointwise hm ?_
    intro Y E π e j _
    exact (Ram.Fast.const E 0).change fun y => (later_zero f (π y) (j y)).symm
  have p := Iter.run (T:=fun x i => chargeFor T x i+M x) (S:=Iter.area M S) (L:=M)
    hn hm (fun _ => Nat.le_add_right ..) (sm.safe hn) start (h.step hm)
  have t : Iter.price N M M (fun x i => chargeFor T x i+M x) = variablePrice M T := by
    funext x
    unfold Iter.price Tour.volume variablePrice
    rw [←Fin.sum_univ_eq_sum_range]
    simp_rw [chargeAt]
  rw [t] at p
  refine ⟨fun _ => Nat.le_add_right ..,sm.sum hn,?_⟩
  exact p.replace (h:=total f) fun x j => by simp [Iter.last,total,later]

end BOne.Arrays
