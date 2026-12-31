import BOne.Visible
import BOne.FrontScan

/-! The score objects for the actual block. The third component of a
query is a position in the right table, not a presumed witness. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
namespace BOne.Screen
open Finset Word3.Rank BOne.Layout
open scoped Classical
variable {T I G H E U C : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C]
  {L : Layout T I G} {s p n : ℕ} [Fact p.Prime]

abbrev Event (_L : Layout T I G) (E : Type) (A : Finset (Fin s → G)) :=
  ↥A × Words T I s × (Fin s → E)

abbrev Input (H E U C : Type) (s : ℕ) :=
  Cells (Fin s → H) (Fin s → E) (Fin s → U) C
abbrev SiteS (H E : Type) (s : ℕ) := Site (Fin s → H) (Fin s → E)
abbrev AxisS (H E U : Type) (s : ℕ) := Ax (Fin s → H) (Fin s → E) (Fin s → U)

variable (B : Block L H E U) {A : Finset (Fin s → G)}
  (ha : ∀ d ∈ A, -d ∈ A)
  (D : Input H E U C s) (ell : (Fin s → U) ≃+ Dig p n)

def flip (d : ↥A) : ↥A := ⟨-d.1,ha _ d.2⟩

theorem inj_flip : Function.Injective (flip ha) := by
  intro d e h
  exact Subtype.ext (neg_injective (congrArg Subtype.val h))

def forward (L : Layout T I G) (w : Event L E A) : Visible L A :=
  ⟨w.1,see L w.1.1 w.2.1⟩

def reverse (L : Layout T I G) (ha : ∀ d ∈ A, -d ∈ A) (w : Event L E A) :
    Visible L A × (Fin s → E) :=
  (⟨flip ha w.1,see L (-w.1.1) (moved L w.1.1 w.2.1)⟩,w.2.2)

def visibleRow (v : Visible L A) : AxisS H E U s :=
  (decode B (representative v.2)).1
def supplier (w : Event L E A) := decode B (moved L w.1.1 w.2.1)
def usable (B : Block L H E U) (v : Visible L A) := good B (representative v.2)

theorem reverse_eq {w v : Event L E A} (h : reverse L ha w = reverse L ha v) :
    (supplier B w).1 = (supplier B v).1 ∧
      (good B w.2.1 → good B v.2.1 → (decode B w.2.1).1 = (decode B v.2.1).1 → w = v) := by
  obtain ⟨d,x,j⟩ := w
  obtain ⟨e,y,k⟩ := v
  have he : d = e := inj_flip ha (congrArg (fun a => a.1.1) h)
  subst e
  have hj : j = k := congrArg Prod.snd h
  subst k
  have hv : see L (-d.1) (moved L d.1 x) = see L (-d.1) (moved L d.1 y) :=
    eq_of_heq (Sigma.mk.inj (show
      (⟨flip ha d,see L (-d.1) (moved L d.1 x)⟩ : Visible L A) =
        ⟨flip ha d,see L (-d.1) (moved L d.1 y)⟩ from congrArg Prod.fst h)).2
  exact ⟨backward B hv,fun hx hy hr => congrArg (fun a => (d,a,j)) (recover B hv hx hy hr)⟩

def contrast (D : Input H E U C s) (ell : (Fin s → U) ≃+ Dig p n) (r : AxisS H E U s) :=
  ell (r.2 - (D.D r.1).1)

omit [AddCommGroup H] [AddCommGroup E] [AddCommGroup C] in
theorem contrast_inj {x y : AxisS H E U s} (h : x.1 = y.1)
    (hc : contrast D ell x = contrast D ell y) : x = y := by
  apply Prod.ext h
  have e := ell.injective hc
  rw [h] at e
  exact sub_left_inj.mp e

/-- The trial contributes only the joint tests, with no precomputed solution. -/
def tests (ha : ∀ d ∈ A, -d ∈ A) (D : Input H E U C s) (ell : (Fin s → U) ≃+ Dig p n) :
    Front (Visible L A) (Event L E A) (Visible L A × (Fin s → E)) (SiteS H E s) p n where
  site v := (visibleRow B v).1
  valid := usable B
  need v := contrast D ell (visibleRow B v)
  read := forward L
  post w := (supplier B w).1.1
  ask w :=
    let q := supplier B w
    let y := (q.2,w.2.2)
    ell (q.1.2 - ((D.F (q.1.1-y)).1 + (D.G y).1))
  code := reverse L ha
  determine _ _ h := congrArg Prod.fst (reverse_eq B ha h).1
  inject w v hw hv h he hc := by
    have hr := contrast_inj D ell he hc
    apply (reverse_eq B ha h).2 ((valid B _ _).mp hw) ((valid B _ _).mp hv)
    exact (read B w.1.1 w.2.1).symm.trans (hr.trans (read B v.1.1 v.2.1))

end BOne.Screen
