import DD.Scale.Index
import DD.Scale.Walk
namespace DD.Scale
open KSum Physical Finset
noncomputable section

def matrix (V : Type) : Network V (V × V) := ⟨id⟩

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def hop (G : Network V E) (c : E → ℝ) (U : Finset V) (F : Finset E) (a : ℝ)
    (x y : V) : Prop := x ∈ U ∧ y ∈ U ∧ Close G c F x y a

structure Level (G : Network V E) (c : E → ℝ) (U : Finset V) (F : Finset E) (a : ℝ)
    (f : V → V) : Prop where
  fixed : ∀ x, f (f x) = f x
  short : ∀ x ∈ U, ∀ y ∈ U, Close G c F x y a → f x = f y
  road : ∀ x y, f x = f y → Relation.ReflTransGen (hop G c U F a) x y

variable {G : Network V E} {c : E → ℝ} {F H : Finset E} {a b : ℝ}
    {T U : Finset V} {f g : V → V} {x y z : V}
namespace Level
variable (h : Level G c T F a f)
include h

omit [DecidableEq V] in
theorem ends (w : f x = f y) (u : x ∈ T) : y ∈ T := by
  have r := h.road x y w
  clear w
  induction r with
  | refl => exact u
  | tail _ e _ => exact e.2.1

omit [DecidableEq V] in
theorem within (u : x ∈ T) : f x ∈ T := h.ends (h.fixed _).symm u

theorem class_sub : T.image f ⊆ T := image_subset_iff.mpr fun _ m => h.within m

theorem returns (e : x ∈ T.image f) : f x = x := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp e
  exact h.fixed _

omit [DecidableEq V] in
theorem outside (m : x ∉ T) : f x = x := by
  have u := h.road x (f x) (h.fixed x).symm
  by_contra d
  have k := u.cases_head.resolve_left (Ne.symm d)
  obtain ⟨_,z,_⟩ := k
  exact m z.1

omit [DecidableEq V] in
theorem factor (k : Level G c T H b g) (sub : F ⊆ H) (u : a ≤ b)
    (p : f x = f y) : g x = g y := by
  have r := h.road _ _ p
  clear p
  induction r with
  | refl => rfl
  | tail _ z ih => exact ih.trans (k.short _ z.1 _ z.2.1 ((z.2.2.within sub).relax u))

omit [DecidableEq V] in
theorem desc (k : Level G c T H b g) (sub : F ⊆ H) (u : a ≤ b) (x : V) :
    g (f x) = g x := h.factor k sub u (h.fixed x)

theorem point (u : x ∈ T.image f) : x ∈ bucket T f x := inside.mpr ⟨h.class_sub u,h.returns u⟩

theorem earlier (k : Level G c T H b g) (sub : F ⊆ H) (u : a ≤ b)
    (v : y ∈ bucket T g x) : f y ∈ bucket T g x := by
  obtain ⟨m,e⟩ := inside.mp v
  exact inside.mpr ⟨h.within m,(h.desc k sub u _).trans e⟩

omit [DecidableEq V] in
theorem identifies (r : Relation.ReflTransGen (hop G c T F a) x y) : f x = f y := by
  induction r with
  | refl => rfl
  | tail _ t rh => exact rh.trans (h.short _ t.1 _ t.2.1 t.2.2)

omit [DecidableEq V] in
theorem traces {W : Type} (j : V → W) (B : Finset V)
    (cl : ∀ x ∈ B, ∀ y ∈ T, f x = f y → y ∈ B)
    (u : ∀ x ∈ B, ∀ y ∈ B, Close G c F x y a → j x = j y)
    (v : x ∈ B) (e : f x = f y) : j x = j y := by
  have path := h.road _ _ e
  clear e
  induction path with
  | refl => rfl
  | @tail z b s q ih =>
    have eq := h.identifies s
    exact ih.trans (u z (cl x v _ q.1 eq) b
      (cl x v _ q.2.1 (eq.trans (h.short _ q.1 _ q.2.1 q.2.2))) q.2.2)
end Level
end
end DD.Scale
