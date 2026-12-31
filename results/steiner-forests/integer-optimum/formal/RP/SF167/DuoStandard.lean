import RP.SF167.PricePair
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


theorem pair_known (hb : b ∈ book g T) (hn : nc g P F b=2)
    (hk : a.known (letter g b)) :
    B.claim b≤B.service D₀ (letter g b) b := by
  have hm : mixed g P F (letter g b) := (by decide : 1<2).trans_eq hn.symm
  obtain ⟨L,M,hl,hr,hp⟩ := B.peak_choice hb hm
  have hd := B.debit_floor hb hn hk hl hr
  have hf := B.pair_funds D₀ hb hn hk
  have hu := arrived_nn a b
  unfold debit at hd
  rw [service,B.total_ready hk]
  by_cases hs : standard a b
  · rw [B.due_std hb hm hs]
    rw [commonFee,ite_eq_left hs] at hf
    unfold balancePeak reserveFace reserveLater at hp
    have hx := le_max_right (0:ℚ)
      (baseline g P F b+futureCap a b-Price.b*B.s (letter g b)+B.boundAt b L M)
    linarith only [hp,hd,hf,hu,hx]
  rw [B.due_odd hb hm hs]
  rw [commonFee,ite_eq_right hs] at hf
  have h₀ := (B.reserve_ok hb hm).1
  unfold reserveFace at h₀
  have hx := le_max_left (0:ℚ)
    (baseline g P F b+futureCap a b-Price.b*B.s (letter g b)+B.boundAt b L M)
  linarith only [h₀,hd,hf,hu,hx,B.extra_time_nn b]

end Brief
end
end R67.Era.Season.Scene
