import RP.SF167.MultiEarly
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {X Y W : Finset V}


/-- Every endpoint promised by a panel is reached from its first station
before any of its direct prizes is collected. -/
def Panel (g : Net V E D) (a : I → Pouch D) (L : Finset I) (u : I → ℚ) (h : ℚ)
    (x : V) (X : Finset V) (c : ℚ) :=
  ∀ H (P : Prefix g a H), Pinned g H P.material x →
    ∃ Q, Advance P Q L x x ∧ (∀ y ∈ X, g.walk Q.material x y) ∧
     charge u P Q ≤ c + h*joinsPaid P Q

theorem Panel.zero (g : Net V E D) (a : I → Pouch D) (L : Finset I)
    (u : I → ℚ) (h : ℚ) (x : V) : Panel g a L u h x {x} 0 := by
  intro H P _
  exact ⟨P,.nil _ _ _,fun _ hy => by rw [mem_singleton.mp hy]; exact g.walk_self _ _,
    by simp [charge,joinsPaid]⟩

theorem Panel.relax (hs : Panel g a L u h x X c)
    (hw : W ⊆ X) (hc : c ≤ k) : Panel g a L u h x W k := by
  intro H P hx
  obtain ⟨Q,hq,h1,h2⟩ := hs H P hx
  exact ⟨Q,hq,fun _ hy => h1 _ (hw hy),h2.trans (add_le_add hc le_rfl)⟩

theorem Panel.tree (g : Net V E D) (a : I → Pouch D) (L : Finset I) (u : I → ℚ)
    (hh : 0 ≤ h) (hw : ∀ v ∈ X, g.walk F x v) :
    Panel g a L u h x X (p*g.bill F) := by
  intro H P hx
  let Q : Prefix g a H := {
    material := P.material ∪ F
    claims := P.claims
    serve := fun i hi j => g.lift_walk (P.serve _ hi j) subset_union_left
    hold := fun i hi => (P.hold _ hi).push (g.walk_self _ _) subset_union_left }
  have hc : Advance P Q L x x := ⟨subset_union_left,Subset.refl _,subset_union_left,g.walk_self _ _⟩
  refine ⟨Q,hc,fun _ hy => g.lift_walk (hw _ hy) subset_union_right,?_⟩
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hh hc.pay_nn))
  dsimp only [charge,debit,Q]
  linarith only [mul_le_mul_of_nonneg_left (g.union_le P.material F) p_pos.le]

theorem Panel.plus (hs : Panel g a L u h x X c) (ht : Panel g a L u h y Y t) (hy : y ∈ X) :
    Panel g a L u h x (X ∪ Y) (c+t) := by
  intro H P hx
  obtain ⟨Q,hq,r1,c1⟩ := hs H P hx
  obtain ⟨R,hr,r2,c2⟩ := ht H Q (hx.push (r1 _ hy) hq.sub)
  have hr' : Advance Q R L x x := ⟨hr.sub,hr.keep,hr.only,g.walk_self _ _⟩
  refine ⟨R,hq.next hr',?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with hv'|hv'
    · exact g.lift_walk (r1 _ hv') hr.sub
    · exact g.walk_trans (g.lift_walk (r1 _ hy) hr.sub) (r2 _ hv')
  · rw [← charge_add _ _ Q _,← joins_add _ Q _]
    linarith only [c1,c2]

/-- The lower table is called in the real prefix, not as a fresh
independent material. The extra fixed h is written into the nominal toll. -/
theorem panel_leg (ht : ∀ H, Deliver g a H u L x y c h) :
    Panel g a L u h x {x,y} (c+h) := by
  intro H P hx
  obtain ⟨Q,hq,h1⟩ := ht H P hx
  refine ⟨Q,⟨hq.sub,hq.keep,hq.only,g.walk_self _ _⟩,?_,by linarith only [h1]⟩
  intro v hv
  rcases mem_insert.mp hv with hv'|hv'
  · rw [hv']; exact g.walk_self _ _
  · rw [mem_singleton.mp hv']; exact hq.path

def witnessed (g : Net V E D) (a : I → Pouch D) (S : Finset I) (X : Finset V) :=
  ∀ i ∈ S,∀ j : Width, (g.ask (a i j)).1 ∈ X ∧ (g.ask (a i j)).2 ∈ X

omit [Fintype V] [DecidableEq V] in
theorem post (P : Prefix g a H) (u : I → ℚ) (hx : Pinned g H P.material x)
    (hs : witnessed g a S X) (hr : ∀ v ∈ X, g.walk P.material x v)
    (hd : Disjoint S P.claims) :
    ∃ Q, Q.material = P.material ∧ Q.claims = P.claims ∪ S ∧
      charge u P Q = -∑ i ∈ S, u i := by
  have hw (i) (hi : i ∈ S) : Known g a P.material i :=
    fun j => g.walk_trans (g.walk_symm (hr _ (hs _ hi j).1)) (hr _ (hs _ hi j).2)
  have ho (i) (hi : i ∈ S) : Pinned g H P.material (g.ask (a i center)).1 :=
    hx.push (hr _ (hs _ hi center).1) (Subset.refl _)
  let Q : Prefix g a H := {
    material := P.material
    claims := P.claims ∪ S
    serve := fun i hi => (mem_union.mp hi).elim (P.serve _) (hw _)
    hold := fun i hi => (mem_union.mp hi).elim (P.hold _) (ho _) }
  refine ⟨Q,rfl,rfl,?_⟩
  dsimp only [charge,debit,Q]
  rw [sum_union hd.symm]
  ring

end
end R67.Parcel
