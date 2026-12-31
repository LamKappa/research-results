import BOne.GridRun

/-! Uniform charged evaluation of an arbitrary row or grid entry.
The bound on a local result follows by asking the program for an
arbitrary index in a counter context. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace BOne.Arrays
open Word3 Word3.Ram Word3.Ram.Counter
variable {X A : Type} [Fintype A] {r : ℕ} {C : Context X}
    {d M L : X → ℕ} {v : (x : X) → (Fin (d x) → A) → ℤ}
    {f : (x : X) → Fin (M x) → ℤ}

def Eval (C : Context X) (M L : X → ℕ) (f : (x : X) → Fin (M x) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ j : (y : Y) → Fin (M (π y)), NatFast E (fun y => (j y).val) →
      Linear E (L ∘ π) (fun y => f (π y) (j y))

theorem Eval.small (h : Eval C M L f) (m : NatFast C M) : Small C f := by
  let V := fun (_ : X) (_ : ℕ) => (0:ℤ)
  have t := h (down C M V C.first le_rfl) Sigma.snd (index m.word V C.first le_rfl)
  obtain ⟨k,hk⟩ := t.word
  exact ⟨k,fun x i => hk ⟨x,i⟩⟩

theorem Eval.run (h : Eval C M L f) (m : NatFast C M) :
    Can C M (fun x => M x*(L x+1)) f :=
  linear m fun e => h e

omit [Fintype A] in
theorem Eval.made (e : A ≃ Fin r)
    (h : Eval C (fun x => r^d x) L (grid e v)) (w : Width C d) :
    Made C e d (fun x => r^d x) (fun x => r^d x*(L x+1)) v := by
  refine ⟨fun _ => le_rfl,?_,h.run (w.capacity _)⟩
  obtain ⟨k,hk⟩ := h.small (w.capacity _)
  exact ⟨k,fun x i => by
    simpa only [grid,Equiv.symm_apply_apply] using hk x (Numbering.vectors e _ i)⟩

theorem sum_grid (e : A ≃ Fin r) (hr : 0 < r) (w : Width C d) (h : Access C d v) :
    Linear C (fun x => r^d x) (fun x => ∑ j, v x j) :=
  (Resolve.signed_sum (w.capacity r) (h.view e hr w)).change fun x =>
    Equiv.sum_comp (Numbering.vectors e (d x)).symm (v x)

theorem Access.dot {u : (x : X) → (Fin (d x) → A) → ℤ}
    (a : Access C d v) (b : Access C d u) (e : A ≃ Fin r) (hr : 0 < r) (w : Width C d) :
    Linear C (fun x => r^d x) (fun x => ∑ i, v x i * u x i) :=
  sum_grid e hr w (a.mul b)

end BOne.Arrays
