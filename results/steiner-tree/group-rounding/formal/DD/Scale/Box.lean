import DD.Scale.Engine
import DD.Scale.Restore
import DD.Scale.Comparison

namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]

def box (buy : Engine V (Edge V E)) (G : Network V E) (w : E → ℚ) (vs : List V)
    (es : List E) (f : V → V) (r : V) (U : List V) (b : ℚ) :=
  let A := buy (augment G f r) (charge w b) vs (catalog vs es) (U.map f) r
  repair G w vs es f r U b A

variable {G : Network V E} {w : E → ℚ} {F : Finset E} {T : Finset V}
  {a d : ℝ} {b : ℚ} {r y : V} {f g j : V → V} {vs U : List V} {es : List E}
  {buy : Engine V (Edge V E)} {ρ : ℕ}

theorem in_one (G : Network V E) (w : E → ℚ) (b : ℚ) (f : V → V) (r x : V) :
    ∃ P, Reach (augment G f r) P r x ∧ bill (fee (charge w b)) P ≤ b := by
  refine ⟨{spoke x},backwards (step (mem_singleton_self _) (Or.inl rfl)),?_⟩
  simp [bill,fee,charge,spoke]

theorem box_correct (p : Good buy ρ d) (pos : 0 ≤ d)
    (s : Band G (fee w) es.toFinset T f g a b) (sa : 0 < a)
    (ratio : (b:ℝ) ≤ ρ * a)
    (m : y ∈ T.image g) (sub : F ⊆ es.toFinset) (q : Level G (fee w) T F b j)
    (av : ∀ i, i ∈ vs) (ea : ∀ i, i ∈ es) (members : U.toFinset = bucket T g y) :
    let R := box buy G w vs es f (f y) U b
    (∀ x ∈ U.toFinset, ∀ z ∈ U.toFinset,
      colors G f (f y) vs es R x = colors G f (f y) vs es R z) ∧
    bill (fee w) R ≤ d * comparisonCost G (fee w) T F a b f j (bucket T g y) := by
  intro R
  have wp : ∀ e, 0 ≤ w e := by
    intro e;have k := s.nn e;unfold fee at k;exact_mod_cast k
  have bp : 0 ≤ b := by exact_mod_cast s.b0.le
  have root := s.big.point m
  have nm := s.representative root
  have ins : insert (f y) (U.map f).toFinset = insert (f y) (U.toFinset.image f) := by rw [mapped]
  have small : insert (f y) (U.map f).toFinset ⊆ T.image f := by
    rw [ins,members];exact insert_subset_iff.mpr ⟨mem_image_of_mem _ (s.big.class_sub m),
      image_mono f (bucket_sub ..)⟩
  have bound := p (augment G f (f y)) (charge w b) vs (catalog vs es) (U.map f) (f y)
    a av (available av ea) (charges wp bp) sa
    (fun x => let ⟨P,u,v⟩ := in_one G w b f (f y) x;⟨P,u,v.trans ratio⟩)
    (fun _ hx _ hy _ path limit => apart s.small wp bp s.order.le
      (fun e => List.mem_toFinset.mpr (ea e)) path limit (small hx) (small hy))
  obtain ⟨B,connected,cost⟩ := compare_cost s sub q nm av ea
  rw [ins,members] at bound
  obtain ⟨br,bb⟩ := bound B connected
  rw [←members] at br
  have ne : U.toFinset.Nonempty := members.symm ▸ bucket_ne m
  exact ⟨(repaid av ea wp bp s.big members ne br).1,
    (repaid av ea wp bp s.big members ne br).2.trans
      (bb.trans (mul_le_mul_of_nonneg_left cost pos))⟩

end
end DD.Scale
