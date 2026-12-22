import RP.SF167.TrackPrice
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [QCode V] [QCode E] [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open R67.Split ForestDP Band.Desk
namespace Track
variable {b' : V → ℚ} {t Y : ℚ} {N : Finset E}


def beginAt (F : Finset E) (p : V → ℚ) :=
  (settle g.ends univ.serial F.serial g.cost p).toFinset

def use (F : Finset E) (p : V → ℚ) (S : Finset V) :=
  (reduce g.ends univ.serial F.serial S.serial g.cost p).toFinset

def changeBy (F : Finset E) (p : V → ℚ) (C : Finset E) (S : Finset V) :=
  (ForestDP.swap g.ends univ.serial F.serial S.serial C.serial g.cost p).toFinset

theorem start_ok (hp : ∀ v, 0 ≤ p v) (F : Finset E) :
    beginAt g F p ⊆ F ∧ g.Stable (beginAt g F p) p ∧
      g.score (beginAt g F p) p ≤ g.score F p := by
  have h := settle_ok (g:=g) (vs:=univ.serial) (by simp) (nodup_serial _) F.serial hp
  rwa [serial_toFinset] at h

theorem change_ok (hf : g.Stable F p) (hs : F ⊆ N) (hd : g.Prices F M p d)
    (ht : 0 ≤ t) (ha : g.Gain N (less t d) C S) :
    let R := F \ use g F p S
    let H := changeBy g F p C S
    R ⊆ F ∧ H ⊆ (F \ R) ∪ C ∧ H ⊆ N ∧ g.Stable H p ∧
      g.score H p + t < g.score F p := by
  have hh := swap_ok (g:=g) (vs:=univ.serial) (es:=F.serial)
    (anchors:=S.serial) (bid:=C.serial) (M:=M) (d:=d) (p:=p)
    (by simp) (nodup_serial _) (by simpa) (by simpa) (by simpa using ha.2.1)
  simp only [serial_toFinset] at hh
  obtain ⟨h1,h2,h3,h4⟩ := hh
  have he : F \ (F \ use g F p S) = use g F p S := by
    have hu : use g F p S ⊆ F := h1
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h => by by_contra hv;exact h.2 ⟨h.1,hv⟩,fun h => ⟨hu h,fun hn => hn.2 h⟩⟩
  refine ⟨sdiff_subset,?_,h2.trans (union_subset (h1.trans hs) ha.1),h3,?_⟩
  · rw [he];exact h2
  change g.score (changeBy g F p C S) p + _ + g.bill (use g F p S ∩ C) ≤ _ at h4
  linarith only [h4,g.gain_net ht ha,g.bill_nn (use g F p S ∩ C)]
end Track
end
end R67.Net
