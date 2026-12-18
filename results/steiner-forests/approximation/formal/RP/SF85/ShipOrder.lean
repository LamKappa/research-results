import RP.SF85.ShipDriver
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


def highest (tax₁ : V × V → ℚ) (Z : Finset (V × V)) (hn : Z.Nonempty) :=
  ForestDP.argmin (fun v => -tax₁ v) Z.serial (Z.serial.head (by simp [hn.ne_empty]))

omit [Fintype V] [DecidableEq V] in
theorem highest_ok (tax₁ : V × V → ℚ) (Z : Finset (V × V)) (hn : Z.Nonempty) :
    highest tax₁ Z hn ∈ Z ∧ ∀ v ∈ Z, tax₁ v ≤ tax₁ (highest tax₁ Z hn) := by
  have ht := ForestDP.minimum (fun v => -tax₁ v) Z.serial
    (Z.serial.head (by simp [hn.ne_empty]))
  refine ⟨?_,fun _ hv => neg_le_neg_iff.mp (ht.2.2 _ (mem_serial.mpr hv))⟩
  apply mem_serial.mp
  rw [highest]
  rcases ht.1 with h|h
  · rw [h];exact List.head_mem _
  exact h

abbrev Signed (g : Net V E D) (a : I → Pouch D) := Σ H : Finset V, Receipt g a H

def visit (tax₁ : V × V → ℚ) (fn : V × V → Action g a) :
    ℕ → Finset (V × V) → ∀ H : Finset V, Prefix g a H → Signed g a
  | 0,_,H,P => ⟨H,P,0⟩
  | n+1,Z,H,P =>
    if hn : Z.Nonempty then
      let v := highest tax₁ Z hn
      let e := depart fn v P
      let R := visit tax₁ fn n (Z.erase v) (insert v.1 H) e.out
      ⟨R.1,R.2.out,e.ticks+R.2.ticks⟩
    else ⟨H,P,0⟩

structure Completes (P : Prefix g a H) (L : Finset I) (u : I → ℚ)
    (pr : V × V → ℚ) (Z : Finset (V × V)) (h : ℚ) (κ : ℕ)
    (r : Signed g a) : Prop where
  sub : P.material ⊆ r.2.out.material
  wins : r.2.out.claims ⊆ L
  provided : Supplied g r.2.out.material Z
  price : debit u r.2.out ≤ debit u P + (∑ v ∈ Z, pr v) + h*(groups P:ℚ)
  counter : r.2.ticks + κ*potential r.2.out L ≤ Z.card*(1+κ) + κ*potential P L

omit [Fintype E] in
omit [QCode V] [QCode I] in
theorem finish (hh : 0 ≤ h) (hc : P.claims ⊆ L) (pr : V × V → ℚ) (u : I → ℚ) (κ : ℕ) :
    Completes P L u pr ∅ h κ ⟨H,P,0⟩ := by
  refine ⟨Subset.refl _,hc,by simp [Supplied],?_,by simp⟩
  simp only [sum_empty,add_zero]
  exact le_add_of_nonneg_right (mul_nonneg hh (Nat.cast_nonneg _))

omit [QCode I] in
theorem visit_ok (d : Driver g a L u κ pr tax₁ fn)
    (hj : Supplied g univ Z₀) (hh : 0 ≤ h) (hb : ∀ v ∈ Z₀, tax₁ v ≤ h)
    (hp : P.claims ⊆ L) (hn : Z₀.card ≤ n) :
    Completes P L u pr Z₀ h κ (visit tax₁ fn n Z₀ H P) := by
  induction n generalizing H P Z₀ h with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    rw [he];exact finish hh hp _ _ _
  | succ n ih =>
    rw [visit]
    split
    next he =>
      let v := highest tax₁ Z₀ he
      let e := depart fn v P
      let R := visit tax₁ fn n (Z₀.erase v) (insert v.1 H) e.out
      obtain ⟨hv,hm⟩ := highest_ok tax₁ Z₀ he
      change v ∈ Z₀ at hv
      obtain ⟨ha,hprice,htick⟩ := depart_ok d P (hj v hv)
      have hsize := card_erase_add_one hv
      have hr : Completes e.out L u pr (Z₀.erase v) (tax₁ v) κ R :=
        ih (fun _ hw => hj _ (mem_erase.mp hw).2) (d.nonneg _)
          (fun _ hw => hm _ (mem_erase.mp hw).2)
          (ha.only.trans (union_subset hp (Subset.refl _))) (by omega)
      refine ⟨Subset.trans ha.sub hr.sub,hr.wins,?_,?_,?_⟩
      · intro w hw
        by_cases h : w=v
        · subst w;exact g.lift_walk ha.path hr.sub
        exact hr.provided _ (mem_erase.mpr ⟨h,hw⟩)
      · change debit u R.2.out ≤ _
        rw [← add_sum_erase Z₀ _ hv]
        change debit u e.out + tax₁ v*(groups e.out:ℚ) ≤ _ at hprice
        linarith only [hprice,hr.price,mul_le_mul_of_nonneg_right (hb v hv)
          (Nat.cast_nonneg (α:=ℚ) (groups P))]
      · change e.ticks + R.2.ticks + κ*potential R.2.out L ≤ _
        rw [← hsize,Nat.succ_mul]
        change e.ticks+κ*potential e.out L ≤ _ at htick
        have h1 := hr.counter
        omega
    next he =>
      rw [not_nonempty_iff_eq_empty.mp he]
      exact finish hh hp _ _ _
end
end R85.Parcel.Dispatch

