import BOne.BitValues
import BOne.ProductWindows

/-! Fixing a genuine bit-level table and a flag once and for all. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Classical
namespace BOne
open BOne.Flag Shell Finset

variable {T I H E U C G : Type} [AddCommGroup T] [AddCommGroup H] [AddCommGroup E]
  [AddCommGroup U] [AddCommGroup G] [DecidableEq I] [Fintype I] [Fintype T]

structure Block (L : Layout T I G) (H E U : Type) [AddCommGroup H] [AddCommGroup E]
    [AddCommGroup U] where
  decode : L.Decoder H E U
  put : Pt H E U → Layout.Word T I
  inverse : Function.LeftInverse decode.point put
  same_tag : ∀ r a b, (put (r,a)).1 = (put (r,b)).1
  same_row : ∀ r a b i, i ∉ L.mask (put (r,a)).1 → (put (r,a)).2 i = (put (r,b)).2 i

namespace Block
variable {L : Layout T I G} (B : Block L H E U)

def encoding : Encoding (Pt H E U) (Layout.Word T I) L.Orbits G :=
  @Orbit.select _ _ G _ L.action B.decode.point B.put B.inverse

def windows (d : G) : Windows B.encoding d where
  I := T
  M := L.Free d
  Z := L.View d
  data := B.decode.parts d
  join := L.pack d
  before _ _ _ := B.decode.old _ _
  after _ _ _ := B.decode.new _ _

theorem views (d : G) :
    (B.windows d).views = ∑ t, 2 ^ (Fintype.card I - L.cross d t) := by
  change ∑ t : T, Fintype.card (L.View d t) = _
  exact sum_congr rfl fun _ _ => L.count_view _ _

theorem missing (d : G) :
    (B.windows d).missing = ∑ t, 2 ^ L.cross d t := by
  change ∑ t : T, Fintype.card (L.Free d t) = _
  exact sum_congr rfl fun _ _ => L.count_free _ _

theorem free_limit {a : ℕ} (ha : ∀ t, (L.mask t).card ≤ a) (d : G)
    (t : (B.windows d).I) :
    Fintype.card ((B.windows d).M t) ≤ 2^a := by
  change Fintype.card (L.Free d (show T from t)) ≤ _
  rw [L.count_free]
  exact Nat.pow_le_pow_right (by decide)
    ((card_le_card sdiff_subset).trans ((L.equal_size d t).symm.le.trans (ha _)))

end Block

namespace Block
variable {V K : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
  {J : ℕ} {L : Layout T I (Grid V J)} (B : Block L H E U)
  [Fintype H] [Fintype E] [Fintype U] [AddCommGroup C]

abbrev High (H : Type) (s : ℕ) := Fin s → H

/-- One fixed flag works for *every* repeated length, all integer
weights and all shifts. The last equality uses the two actual keys. -/
theorem read_all (K : Type) [Field K] [Module K V] (hq : 3 ≤ Fintype.card V) (hJ : 1 ≤ J)
    (B : Block L H E U) (C : Type) [AddCommGroup C] :
    ∃ g : Change K V J, ∀ b s : ℕ,
      let live := (depth g).live (b*s) s
      let q := Fintype.card V
      q^(b*s) * live.card ≤ (3*((J+2)*q^J))^s ∧
      q^(b*s) * (∑ d ∈ live, (Windows.tensor B.windows d).views) ≤
        (3*((J+2)*∑ d, ∑ t, 2 ^ (Fintype.card I - L.cross d t)))^s ∧
      q^(b*s) * (∑ d ∈ live, (Windows.tensor B.windows d).missing) ≤
        (3*((J+2)*∑ d, ∑ t, 2 ^ L.cross d t))^s ∧
      (0 < b*s →
        ∀ (D : Cells (High H s) (High E s) (High U s) C) (A : Shifts (High H s) (High E s) (High U s) C)
          (z : Site (High H s) (High E s)) (y : High H s),
          let p := D.request A z y
          let v := D.vector A (D.field A p)
          (B.encoding.blocks s).names.folded g (b*s) v p -
          (∑ d ∈ live, Names.gain g (b*s) d * (Windows.tensor B.windows d).ledger D A p) = D.raw z y) := by
  obtain ⟨g,hg⟩ := simultaneously K hq hJ (fun d => (B.windows d).views)
    (fun d => (B.windows d).missing)
  refine ⟨g,fun b s => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := hg b s
  refine ⟨h₀,?_,?_,?_⟩
  · simp_rw [Windows.views_tensor]
    simp_rw [B.views] at h₁ ⊢
    exact h₁
  · simp_rw [Windows.missing_tensor]
    simp_rw [B.missing] at h₂ ⊢
    exact h₂
  · exact fun hb D A z y => D.dictionary_recovery A (B.encoding.blocks s) g
      (Windows.tensor B.windows) hb z y

end Block
end BOne
