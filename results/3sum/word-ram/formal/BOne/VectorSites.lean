import BOne.SignedSeries
import BOne.SavedVec
import Word3.SeriesJoin

/-! Enumerating one axis of a variable-dimensional grid. The
array slots are ordinary base-r numbers with the low digit first. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y A : Type} [Fintype A] {r : ℕ} {C : Context X} {E : Context Y}
    {π : Y → X} {d : X → ℕ} {v : (x : X) → (Fin (d x) → A) → ℤ}

def grid (e : A ≃ Fin r) {d : X → ℕ}
    (v : (x : X) → (Fin (d x) → A) → ℤ) (x : X) (j : Fin (r^d x)) :=
  v x ((Numbering.vectors e (d x)).symm j)

def Access (C : Context X) (d : X → ℕ) (v : (x : X) → (Fin (d x) → A) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ j : (y : Y) → Fin (d (π y)) → A,
    Series E (N:=d ∘ π) j → Ram.Fast E (fun y => v (π y) (j y))

def Light (C : Context X) {d : X → ℕ} (v : (x : X) → (Fin (d x) → A) → ℤ) :=
  ∃ k, ∀ x j, (v x j).natAbs ≤ (C.n x+2)^k

omit [Fintype A] in
theorem Light.grid (h : Light C v) (e : A ≃ Fin r) :
    Small C (N:=fun x => r^d x) (grid e v) := by
  obtain ⟨k,l⟩ := h
  exact ⟨k,fun _ _ => l _ _⟩

omit [Fintype A] in
theorem Access.pull (h : Access C d v) (b : Embeds E C π) :
    Access E (d ∘ π) (fun y => v (π y)) :=
  fun ⦃_ _ _⦄ e => h (b.chain e)

theorem unpack (e : A ≃ Fin r) (hr : 0 < r) (w : Width C d)
    (j : (x : X) → Fin (r^d x)) (h : NatFast C (fun x => (j x).val)) :
    Series C (N:=d) (fun x => (Numbering.vectors e (d x)).symm (j x)) :=
  Series.unpack hr e w (h.change fun _ => by rw [Equiv.apply_symm_apply])

theorem Access.view (h : Access C d v) (e : A ≃ Fin r) (hr : 0 < r) (w : Width C d) :
    Fill.Local C (fun x => r^d x) (grid e v) :=
  fun b j hj => h b _ (unpack e hr (w.pull b) j hj)

omit [Fintype A] in
theorem access (e : A ≃ Fin r) (hr : 0 < r) (w : Width C d)
    (h : Fill.Local C (fun x => r^d x) (grid e v)) :
    Access C d v := by
  intro Y E π u j hj
  have t := h u (fun y => Numbering.vectors e _ (j y)) (hj.pack (w.pull u) hr e)
  exact t.change fun _ => by simp [grid]

theorem Access.bound (h : Access C d v) (e : A ≃ Fin r) (hr : 0 < r) (w : Width C d) :
    Light C v := by
  obtain ⟨k,hk⟩ := Resolve.local_word (h.view e hr w) (w.capacity r)
  refine ⟨k,fun x j => ?_⟩
  simpa only [grid,Equiv.symm_apply_apply] using hk x (Numbering.vectors e (d x) j)

omit [Fintype A] in
theorem update {x : (z : X) → Fin (d z) → A} (u : Series C x)
    {i : (z : X) → Fin (d z)} (h : NatFast C (fun z => (i z).val)) (a : A) :
    Series C (N:=d) (fun z => Function.update (x z) (i z) a) := by
  constructor
  intro Y E π b j hj
  have t : Tests E (fun y => j y = i (π y)) := by
    have g : Tests E (fun y => (j y).val = (i (π y)).val) := hj.eq (b.nat h)
    exact g.change fun _ => Fin.ext_iff.symm
  exact (Static.ite t (.const E a) (u.get b j hj)).change fun y => by
    by_cases k : j y = i (π y) <;> simp [k]

end BOne.Arrays
