import RP.SF167.WideCash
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
variable (D₀ : Comparison a cfg) (key : Mask D → D)


theorem three_late (hb : b ∈ book g T) (hn : nc g P F b=3) (hw : weight g F b=3)
    (hk : ¬a.known (letter g b)) :
    B.claim b≤B.service D₀ (letter g b) b := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hm : mixed g P F (letter g b) := (by decide : 1<3).trans_eq hn.symm
  obtain ⟨hs,hl,_⟩ := indistinct a hb hk
  have hh : m₀ g P F b∈[0,1,2] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have he := (B.price_ok hi).triple.2 _ hh
  dsimp only [Price.point] at he
  rw [service,B.due_odd hb hm hs,B.three_raw hn hw,B.loan_no hm hk,v]
  linarith only [he,B.triple_collect hb hm hn hw,B.carry_nn D₀ hi,B.ready_ge (letter g b),
    stranded_one a hb hm hk (hn.trans hw.symm)]

theorem three_service (hb : b ∈ book g T) (hn : nc g P F b=3) (hw : weight g F b=3) :
    B.claim b≤B.service D₀ (letter g b) b := by
  by_cases hk : a.known (letter g b)
  · exact B.three_known D₀ hb hn hw hk
  exact B.three_late D₀ hb hn hw hk

omit [Fintype E] [DecidableEq D] in
theorem wide_base (a : Scene g P F h Y T) (hb : b ∈ book g T) (hn : 3 ≤ nc g P F b) :
    baseline g P F b ≤ Price.a := by
  have ha := Nat.cast_le (α:=ℚ) |>.mpr (site_counts a hb).1
  have hz : 0<(nc g P F b:ℚ) := Nat.cast_pos.mpr (by omega)
  rw [baseline,div_le_iff₀ (by positivity : 0<3*(nc g P F b:ℚ))]
  linarith only [mul_le_mul_of_nonneg_left ha Price.g0.le]

theorem upper_caps (hb : b ∈ book g T) :
    B.faceDue b+B.earlyDue b≤ (nc g P F b:ℚ)*Price.K ∧
    B.faceDue b≤ (m₀ g P F b:ℚ)*Price.K := by
  obtain ⟨_,hj,_,he,_,_⟩ := site_counts a hb
  have hx : B.faceDue b≤ (m₀ g P F b:ℚ)*Price.K :=
    (B.due_cap b).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) Price.c0.le)
  have hh : (m₀ g P F b:ℚ)+(e₀ a b:ℚ) ≤ nc g P F b := by exact_mod_cast he
  exact ⟨by linarith only [B.next_cap b,hx,mul_le_mul_of_nonneg_right hh Price.c0.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) (e₀ a b)) Price.c0.le],hx⟩

end Brief
end
end R67.Era.Season.Scene
