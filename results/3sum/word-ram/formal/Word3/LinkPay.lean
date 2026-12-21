import Word3.LinkTrialCode

/-! The output interface uses the same target-order index as the
query. Both weights are indexed by the retrieved source positions.
The caller chooses a layout and supplies routines for computing real
cell addresses and source operands. -/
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

variable {s : X → Sample α b} {fa fb : X → α → ℤ} {δ : X → ℕ}

abbrev Site (s : Sample α b) :=
  Point α p s.d (Fin s.a) (HeaderSpace p k) (SourceEnd p k)

structure Pay (C : Context X) (s : X → Sample α b)
    (S : (x : X) → Array (Site (s x))) (fa fb : X → α → ℤ) (δ : X → ℕ) : Prop where
  cells : ∀ x c, c ∈ (s x).L.target → ∀ e f, (S x).valid (c,e,f)
  margin : ∀ x a, a ∈ (s x).L.left → ∀ b, b ∈ (s x).L.right → (fa x a * fb x b).natAbs ≤ δ x
  first : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : Y → ℕ, NatFast E j → (∀ y, j y < (s (π y)).L.left.card) →
      Fast E (fun y => fa (π y) ((s (π y)).ξ (j y)))
  second : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : Y → ℕ, NatFast E j → (∀ y, j y < (s (π y)).L.right.card) →
      Fast E (fun y => fb (π y) ((s (π y)).η (j y)))
  locate : ∀ {Y : Type} {E : Context Y} {π : Y → X}, Embeds E C π →
    ∀ j : Y → ℕ, NatFast E j → (∀ y, j y < (s (π y)).L.target.card) →
    ∀ e : (y : Y) → Direct p (s (π y)).d, Series E e →
    ∀ f : (y : Y) → Full p k (s (π y)).a, Series E f →
      NatFast E (fun y => (S (π y)).atWord ((s (π y)).ζ (j y),e y,f y))

variable {S : (x : X) → Array (Site (s x))}

def Verifies (C : Context X) (s : X → Sample α b)
    (S : (x : X) → Array (Site (s x))) (fa fb : X → α → ℤ) (δ : X → ℕ)
    (body : Ram.Code) (c : ℕ) :=
  ∀ z ≥ c, ∀ x D, Enough C z x D →
    Validation b (s x).ids (s x).R (s x).g (s x).t (s x).L (s x).τ (fa x) (fb x)
      (s x).requestsN (s x).rightN (s x).ticketsN (s x).req (s x).η (s x).left
      (C.ready x D) D (C.fence x) (S x) body (fee (C.n x) z) (δ x)

theorem Pay.code (h : Feed C s) (pay : Pay C s S fa fb δ) (low : C.first ≤ 40) :
    ∃ body c, Verifies C s S fa fb δ body c := by
  let q := three C (fun x => (s x).requestsN) (fun x => (s x).rightN) (fun x => (s x).ticketsN)
  have e := q.down low
  have src := h.pull e
  have i := read_pos e h.targets (fun y => y.2.1) 18
    (by change 18 < 40;decide) (fun h => h.2.1)
  have j := read_cursor e h.right.count (fun y => y.2.2.1) 31
    (by change 31 < 40;decide) (fun h => h.2.2.1)
  have u := read_cursor e h.tickets (fun y => y.2.2.2) 39
    (by change 39 < 40;decide) (fun h => h.2.2.2)
  obtain ⟨direct,hi,flag⟩ := src.check i (fun y => y.2.1.isLt)
    j (fun y => y.2.2.1.isLt) u (fun y => y.2.2.2.isLt)
  have left := pay.first e _ (u.div src.factor) (fun y => (s y.1).validA y.2.2.2.isLt)
  have right := pay.second e _ j (fun y => y.2.2.1.isLt)
  have atWord := pay.locate e _ (i.div src.static) (fun y => (s y.1).validC y.2.1.isLt)
    _ direct _ hi
  obtain ⟨body,c,hb⟩ := four_values (by exact le_rfl) flag atWord left right
  refine ⟨body,c,?_⟩
  intro z hz x D ok i hi j hj a ha _ m hm fit h18 h31 h39
  let y := (⟨x,⟨i,hi⟩,⟨j,hj⟩,⟨a,ha⟩⟩ : Three (fun x => (s x).requestsN)
    (fun x => (s x).rightN) (fun x => (s x).ticketsN))
  refine (hb z hz y D m (ok.pull e) ⟨hm,h18,h31,h39⟩ fit).imp ?_
  rintro n ⟨flag,addr,hx,hy,keep⟩
  have lc := (s x).orderC.member ((s x).validC hi)
  have la := (s x).orderA.member ((s x).validA ha)
  have lb := (s x).orderB.member hj
  refine ⟨⟨?_,fun _ => pay.cells _ _ lc _ _,fun _ => addr,fun _ => hx,fun _ => hy,
    fun _ => pay.margin _ _ la _ lb⟩,keep⟩
  change n 40 ≠ 0 ↔ (s x).accept i j a
  change n 40 = (boolNat ((s x).accept i j a):ℤ) at flag
  by_cases he : (s x).accept i j a <;> simp [he,flag,boolNat]

end Word3.Probe.Link
