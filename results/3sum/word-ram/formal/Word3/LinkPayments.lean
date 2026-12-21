import Word3.LinkRelative

/-! Read-only data needed for an arbitrary signed update panel.
Every weight is addressed by a surviving primary position. Positions
are loaded from the same arrays as the corresponding key fields. -/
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
variable {P : X → Panel α b} {Y : Type} {E : Context Y} {π : Y → X}
variable {S : (x : X) → Array (P x).Cell}
  {fa fb : X → α → ℤ} {δ : X → ℕ} {hb : 0 < b.batches}

structure Payments (C : Context X) (P : X → Panel α b)
    (S : (x : X) → Array (P x).Cell) (fa fb : X → α → ℤ) (δ : X → ℕ) : Prop where
  cells : ∀ x c, c ∈ (P x).L.target → ∀ e f, (S x).valid (c,e,f)
  margin : ∀ x a, a ∈ (P x).L.left → ∀ b, b ∈ (P x).L.right → (fa x a * fb x b).natAbs ≤ δ x
  first : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : Y → ℕ, NatFast E j → (∀ y, j y < (P (π y)).L.left.card) →
      Fast E (fun y => fa (π y) ((P (π y)).ξ (j y)))
  second : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : Y → ℕ, NatFast E j → (∀ y, j y < (P (π y)).L.right.card) →
      Fast E (fun y => fb (π y) ((P (π y)).η (j y)))
  locate : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : Y → ℕ, NatFast E j → (∀ y, j y < (P (π y)).L.target.card) →
    ∀ e : (y : Y) → Direct p (P (π y)).d, Series E e →
    ∀ f : (y : Y) → Full p k (P (π y)).a, Series E f →
      NatFast E (fun y => (S (π y)).atWord ((P (π y)).ζ (j y),e y,f y))

omit [Fact p.Prime] in
theorem Payments.toPay (h : Payments C P S fa fb δ) (hb : 0 < b.batches) :
    Pay (session C P) (choice hb P)
      (fun y => S y.1) (fun y => fa y.1) (fun y => fb y.1) (fun y => δ y.1) :=
  ⟨fun _ => h.cells _,fun _ => h.margin _,
    fun e => h.first ((session_down C P).chain e),
    fun e => h.second ((session_down C P).chain e),
    fun e => h.locate ((session_down C P).chain e)⟩

theorem Payments.compile (h : Payments C P S fa fb δ) (hb : 0 < b.batches)
    (src : Source C P) (low : C.first ≤ 40) (free : Independent C) :
    ∃ body c, Relative (session C P) (choice hb P)
      (fun y => S y.1) (fun y => fa y.1) (fun y => fb y.1) (fun y => δ y.1) body c :=
  (h.toPay hb).relative (session_feed src hb) low (session_ind _ free)

end Word3.Probe.Link
