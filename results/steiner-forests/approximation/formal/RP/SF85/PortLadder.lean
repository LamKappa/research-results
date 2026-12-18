import RP.SF85.PortCompare
namespace R85.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {X Y W : Finset V}
variable [Fintype E] {q : V → V → ℚ}
open Net.Band
variable {r : ℕ} {tax : I → ℚ}


/-- The printed tariff and the required two-neighbor separation are
properties of the public bands, independent of the comparison. -/
structure Level (S : Finset I) (tax : I → ℚ) (h : ℚ) where
  radius : ℚ
  rent : ℚ
  mem : ℕ
  width : ℕ
  legs : ℕ
  nonnegative : 0 ≤ radius
  gap : h ≤ 2*radius
  base : 0 ≤ rent
  full : ∀ i ∈ S, rent ≤ tax i
  distance : 2*radius ≤ (mem:ℚ)*rent
  room : ∀ i ∈ S, 4*h ≤ tax i
  positive : 1 ≤ legs

namespace Level
variable (l : Level S tax h)
def cost (l : Level S tax h) (g : Net V E D) (a : I → Pouch D) (q : V → V → ℚ) (u : I → ℚ) :=
  scan g a S q u tax h l.radius l.width l.legs l.mem (2*S.card+1)

theorem run (hd : Desk g a u L h q) (hsep : Disjoint L S) :
    Standalone g a (L ∪ S) u ∨
      Desk g a u (L ∪ S) (4*l.radius) (l.cost g a q u) :=
  next_level hd hsep l.nonnegative l.gap l.base l.full l.distance l.width
    l.positive (Nat.succ_pos _)

theorem comparison (hh : 0 ≤ h)
    (ha : Layout g a S q u tax h l.radius l.width l.legs true x y T c) :
    l.cost g a q u x y ≤ c + 4*l.radius := by
  obtain ⟨s,hp,_,hd,hlen,he⟩ := ha.path hh l.room l.positive
  have h1 : s.length ≤ 2*S.card+1 := by
    change s.length ≤ 2*T.card+1 at hlen
    have := card_le_card ha.sub
    omega
  have h2 : spare h true ≤ 4*l.radius := by
    simp only [spare,ite_true]
    linarith only [l.gap]
  exact (table_le l.mem hp hd h1).trans (he.trans (add_le_add le_rfl h2))
end Level

inductive Ladder (g : Net V E D) (a : I → Pouch D) (u tax : I → ℚ) :
    Finset I → ℚ → (V → V → ℚ) → ℕ → Prop
  | none : Ladder g a u tax ∅ 0 (direct g) 0
  | step {L S : Finset I} {h : ℚ} {q : V → V → ℚ} {n : ℕ}
      (prior : Ladder g a u tax L h q n) (hp : S.Nonempty) (sep : Disjoint L S)
      (l : Level S tax h) :
      Ladder g a u tax (L ∪ S) (4*l.radius) (l.cost g a q u) (n+1)

theorem Ladder.bound (h0 : Ladder g a u tax L h q n) :
    n ≤ L.card ∧ 0 ≤ h := by
  induction h0 with
  | none => simp
  | step _ hp sep l ih =>
    rw [card_union_of_disjoint sep]
    have := card_pos.mpr hp
    exact ⟨by omega,mul_nonneg (by norm_num) l.nonnegative⟩

theorem Ladder.decode (h0 : Ladder g a u tax L h q n) :
    Standalone g a L u ∨ Desk g a u L h q := by
  induction h0 with
  | none => exact .inr (ground _ _ _)
  | step _ _ sep l ih =>
    rcases ih with hit|hd
    · exact .inl (hit.allow subset_union_left)
    · exact l.run hd sep

end
end R85.Parcel

