import BOne.Binary

/-! Realization from cardinalities. The right high digit vector is
represented independently. The row label uses exactly the input
dimensions that were removed from the row bit budget. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Binary
open Layout Finset

abbrev Dg (p m : ℕ) := Fin m → ZMod p
variable {p H E U a k σ : ℕ} [Fact p.Prime]
variable {T G I : Type} [AddCommGroup T] [AddCommGroup G] [Fintype T]
  [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] [AddCommGroup T] in
theorem available (h : p ≤ 2^k) (dims : a+σ = H+E+U)
    (tag : p^σ ≤ Fintype.card T) :
    Nonempty (Payload T (Fin a × Fin k) (Fin H × Fin k) (Dg p H) (Dg p E) (Dg p U)) := by
  have e : Module.finrank (ZMod p) (Dg p a × Dg p σ) =
      Module.finrank (ZMod p) (Ax (Dg p H) (Dg p E) (Dg p U)) := by
    simp only [Ax,Site,Dg,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    exact dims
  let f := LinearEquiv.ofFinrankEq _ _ e
  obtain ⟨g,hg⟩ := cover_tag (B:=Dg p σ) (T:=T) (by
    simpa [Dg,ZMod.card] using tag)
  let u : Dg p a →+ Ax (Dg p H) (Dg p E) (Dg p U) :=
    { toFun x := f (x,0)
      map_zero' := f.map_zero
      map_add' x y := by rw [← f.map_add];simp }
  refine ⟨payload h (fun t => f (0,g t)) u (AddMonoidHom.id (Dg p H))
    (fun x => ⟨x,rfl⟩) ?_⟩
  intro r
  obtain ⟨⟨x,y⟩,rfl⟩ := f.surjective r
  obtain ⟨t,rfl⟩ := hg y
  exact ⟨t,x,by change f (x,0)+f (0,g t)=_;rw [←f.map_add];simp⟩

theorem block_exists (L : Layout T I G) (h : p ≤ 2^k) (dims : a+σ = H+E+U)
    (tag : p^σ ≤ Fintype.card T) (src : ∀ t, (L.mask t).card = H*k)
    (room : (a+H)*k ≤ Fintype.card I) :
    Nonempty (Block L (Dg p H) (Dg p E) (Dg p U)) := by
  obtain ⟨D⟩ := available h dims tag
  have hr (t : T) : Fintype.card (Fin a × Fin k) ≤ (L.mask t)ᶜ.card := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,card_compl,src]
    rw [Nat.add_mul] at room
    omega
  have hs (t : T) : Fintype.card (Fin H × Fin k) ≤ (L.mask t).card := by
    simp [src]
  obtain ⟨L'⟩ := placement L hr hs
  exact ⟨L'.block D⟩

end BOne.Binary
