import RP.SF85.ShipChoice
namespace R85.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m : Bucket.Dial} {n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}

open Bucket Net
variable {y₀ : I → ℚ} {j₀ : I → ℕ} {ls : List (Finset (Spec V I))}

variable {Z₀ : Finset (V × V)} {pv : V × V} {pr tax₁ : V × V → ℚ}
    {fn : V × V → Action g a}


structure Driver (g : Net V E D) (a : I → Pouch D) (L : Finset I) (u : I → ℚ)
    (κ : ℕ) (pr tax₁ : V × V → ℚ) (fn : V × V → Action g a) : Prop where
  nonneg : ∀ v, 0 ≤ tax₁ v
  ship : ∀ v, g.walk univ v.1 v.2 →
    Offers g a L u v.1 v.2 (pr v-2*tax₁ v) (tax₁ v) κ 1 (fn v)

theorem driver (hy : ∀ i ∈ S, 0 < y₀ i) (hc : Clean g a y₀ u m S) :
    Driver g a S u (overhead m S) (amount g a y₀ u m S)
      (weight g a y₀ u m S) (sendBy g a y₀ u m S) := by
  refine ⟨fun v => (each_ok hy hc (preferred g a y₀ u m S v)).desk.fee,?_⟩
  intro v hw
  rw [amount,ite_eq_left ((Net.Band.Desk.can_test _ _ _ _).mpr hw),listPrice,weight,
    add_sub_cancel_right]
  exact (each_ok hy hc (preferred g a y₀ u m S v)).use _ _ hw

omit [Fintype E] in
omit [QCode V] [QCode I] in
theorem introduced (P : Prefix g a H) (L : Finset I) (x : V) :
    potential (P.introduce x) L ≤ potential P L + 1 := by
  have h : groups (P.introduce x) ≤ groups P + 1 := by
    exact_mod_cast P.one_more x
  change groups (P.introduce x) + (L \ P.claims).card ≤ groups P + (L \ P.claims).card + 1
  omega

def depart (fn : V × V → Action g a) (v : V × V) (P : Prefix g a H) :=
  fn v (insert v.1 H) (P.introduce v.1)

omit [QCode V] [QCode I] in
theorem depart_ok (h : Driver g a L u κ pr tax₁ fn)
    (P : Prefix g a H) (hw : g.walk univ pv.1 pv.2) :
    let e := depart fn pv P
    Advance (P.introduce pv.1) e.out L pv.1 pv.2 ∧
    debit u e.out + tax₁ pv*(groups e.out:ℚ) ≤ debit u P + pr pv + tax₁ pv*(groups P:ℚ) ∧
    e.ticks + κ*potential e.out L ≤ 1+κ + κ*potential P L := by
  obtain ⟨ha,hb,hc⟩ := h.ship pv hw _ (P.introduce pv.1)
    ⟨_,mem_insert_self _ _,g.walk_self _ _⟩
  refine ⟨ha,?_,?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (P.one_more pv.1) (h.nonneg pv)
    unfold charge joinsPaid at hb
    have h2 : debit u (P.introduce pv.1) = debit u P := rfl
    unfold depart
    linarith only [hb,h1,h2]
  · have h1 := Nat.mul_le_mul_left κ (introduced P L pv.1)
    rw [Nat.mul_succ] at h1
    have h2 := hc L (Subset.refl _)
    unfold depart
    omega
end
end R85.Parcel.Dispatch

