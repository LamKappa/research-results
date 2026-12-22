import RP.SF167.PeakTerms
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


omit [Fintype E] [DecidableEq D] in
theorem state_pair (a : Scene g P F h Y T) (hb : b ∈ book g T) (hn : nc g P F b=2) :
    (m₀ g P F b,j₀ a b,e₀ a b) ∈ Price.pairs ∧ u₀ a b=2-j₀ a b-e₀ a b := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := site_counts a hb
  refine ⟨?_,by omega⟩
  have H : ∀ m j : Fin 3, ∀ e : Fin 2, j.val≤m.val → m.val+e.val≤2 →
      (m.val,j.val,e.val) ∈ Price.pairs := by decide +kernel
  exact H ⟨m₀ g P F b,by omega⟩ ⟨j₀ a b,by omega⟩ ⟨e₀ a b,by omega⟩ h₁ (h₃.trans_eq hn)

def pairYield (b : Occ V E) :=
  let i := letter g b
  if decide (weight g F b≠2) then Price.Z (B.s i) (Pricing.fraction g P h i) (B.v i) (B.back i)
  else Price.X (B.s i) (Pricing.fraction g P h i) (B.v i) (B.back i)
def extraWidth (g : Net V E D) (F : Finset E) (b : Occ V E) :=
  if weight g F b=2 then (0:ℚ) else ((weight g F b:ℚ)-3)*Price.C

theorem pair_income (hn : nc g P F b=2) :
    B.raw (letter g b) b=B.pairYield b+B.move (letter g b)+extraWidth g F b := by
  have he : (owners g P F (letter g b)).card=2 := hn
  by_cases hw : weight g F b=2
  · simp only [raw,norm,refundPart,splitPart,held,doublePart,extraWidth,he,hw,hn,ite_true,
      pairYield,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,
      Nat.cast_ofNat,Price.X]
    ring
  simp only [raw,norm,refundPart,splitPart,held,doublePart,extraWidth,he,hn,hw,Ne.symm hw,
    ite_true,ite_false,pairYield,decide_eq_true hw,Price.Z]
  ring

omit [Fintype E] [DecidableEq D] in
theorem width_nn (a : Scene g P F h Y T) (hb : b ∈ book g T) (hn : nc g P F b=2) :
    0≤extraWidth g F b := by
  have wh := size_of_owners a hb
  unfold extraWidth
  split
  · exact le_rfl
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 3 ≤ weight g F b by omega)))
    (by norm_num [Price.C,Price.grid])

def debit (b : Occ V E) (L M : Price.Plan) :=
  -(B.matchFee b)*B.s (letter g b)-(u₀ a b:ℚ)*Price.d+faceCap a b+
    max 0 (baseline g P F b+futureCap a b-Price.b*B.s (letter g b)+B.boundAt b L M)

theorem debit_floor (hb : b ∈ book g T) (hn : nc g P F b=2)
    (hk : a.known (letter g b)) {L M} (hl : usePlan L) (hr : usePlan M) :
    B.debit b L M ≤ B.raw (letter g b) b := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hm : mixed g P F (letter g b) := (by decide : 1<2).trans_eq hn.symm
  obtain ⟨ht,hu⟩ := state_pair a hb hn
  obtain ⟨r₁,h₁⟩ := hl
  obtain ⟨r₂,h₂⟩ := hr
  have he := (B.price_ok hi).known_ok _ ht (decide (weight g F b≠2)) _ _ _ _ h₁ h₂
  have ha : (B.base (letter g b)).loan (B.state (letter g b))+B.debit b L M ≤
      B.pairYield b := by
    have hj : baseline g P F b=Price.a*((m₀ g P F b:ℚ)+4)/6 := by
      rw [baseline,hn,Nat.cast_ofNat];ring
    simp only [debit,matchFee,hj,hu,boundAt]
    exact he
  rw [B.pair_income hn,B.loan_yes hm hk]
  linarith only [ha,width_nn a hb hn]

end Brief
end
end R67.Era.Season.Scene
