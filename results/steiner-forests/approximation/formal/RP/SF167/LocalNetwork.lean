import RP.SF167.LocalPackage
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable {Q : Partition V} {S O : Finset (Finset V)} {I L : Finset (Mask D)}


def withinOwners (a : Scene g P F h Y T) (Q : Partition V) :=
  (g.labels P h).filter fun i => a.known i ∧ together g P F Q i

theorem basic_network (hi : ∀ i ∈ I,a.known i ∧ owners g P F i ⊆ S) :
    Port.Resolves (S.biUnion R.names) I := by
  intro z hz h₀
  funext d
  let J := g.target P F d
  by_cases hJ : J ∈ S
  · have ht : z ∈ rows id (Season.present g P F T a.cap J) :=
      rows_mono id (fun i hi' => a.maybe_member ((hi i hi').1 J)) hz
    apply (a.basis J).detects _ ht _ d rfl
    exact fun d' hd' => h₀ _ (mem_biUnion.mpr ⟨J,hJ,R.includes J hd'⟩)
  have hx : rows id I ≤ freePart g P F J := by
    apply rows_le.mpr
    intro i hi' x hx
    by_contra hn
    exact hJ ((hi i hi').2 (owner_iff.mpr ⟨x,hn,hx⟩))
  exact hx hz d rfl

omit [DecidableEq D] tune in
theorem private_insert {W : Finset D} {σ : Mask D} {d : D}
    (hI : Port.Resolves W I) (hd : d ∈ W) (hs : σ d ≠ 0) (hi : ∀ i ∈ I, i d=0) :
    Port.Resolves W (insert σ I) := by
  intro z hz h₀
  have hx : rows id I ≤ (LinearMap.proj (R:=Bit) (φ:=fun _ : D => Bit) d).ker :=
    rows_le.mpr fun _ h => hi _ h
  rw [rows_insert] at hz
  obtain ⟨x,hx',y,hy,he⟩ := Submodule.mem_sup.mp hz
  rcases Binary.unique_span hx' with h|h
  · rw [h,zero_add] at he
    exact hI z (he ▸ hy) h₀
  have h₁ := h₀ d hd
  rw [←he,h,Pi.add_apply,show y d=0 from hx hy,add_zero] at h₁
  exact (hs h₁).elim

omit [DecidableEq D] tune in
theorem add_private {W : Finset D} {f : Mask D → D}
    (hI : Port.Resolves W I)
    (hl : ∀ j ∈ L, f j ∈ W ∧ j (f j) ≠ 0 ∧ (∀ i ∈ I,i (f j)=0) ∧
      ∀ i ∈ L,i≠j → i (f j)=0) : Port.Resolves W (I ∪ L) := by
  induction L using Finset.induction_on with
  | empty => simpa using hI
  | @insert j L hn ih =>
    have he := hl _ (mem_insert_self j L)
    have hh := ih (fun i hi => by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hl _ (mem_insert_of_mem hi)
      exact ⟨h₁,h₂,h₃,fun _ h => h₄ _ (mem_insert_of_mem h)⟩)
    rw [union_insert]
    apply private_insert hh he.1 he.2.1
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact he.2.2.1 _ h
    exact he.2.2.2 _ (mem_insert_of_mem h) (fun h' => hn (h' ▸ h))

theorem base_subset [Nonempty V] (hg : Docket.Grouped V cfg.b Q)
    (primary : Bool) (run : Finset V → Bool) (O : Finset (Finset V))
    (hi : I ⊆ withinOwners a Q) (ho : ∀ i ∈ I,owners g P F i ⊆ O) :
    (∑ i ∈ I,B.available i) ≤ ∑ J ∈ O,B.offer R primary run J := by
  let M := fun S : Finset (Finset V) => I.filter fun i => owners g P F i ⊆ S
  apply B.grouped R primary run hg O M
  · exact fun _ _ _ h => (mem_filter.mp (hi (mem_filter.mp h).1)).1
  · intro S _
    apply B.basic_network R
    intro i h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp (hi h₁)).2.1,subset_inter h₂ (ho _ h₁)⟩
  intro i h
  obtain ⟨S,hS,hh⟩ := (mem_filter.mp (hi h)).2.2
  exact mem_biUnion.mpr ⟨_,hS,mem_filter.mpr ⟨h,hh⟩⟩

end Brief
end
end R67.Era.Season.Scene
