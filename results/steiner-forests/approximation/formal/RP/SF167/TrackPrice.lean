import RP.SF167.SplitCompute
import RP.SF167.DeskScanner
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


def localPrice (F : Finset E) (p : V → ℚ) (U : Finset V) : V → ℚ :=
  match U.serial.head? with
  | none => fun _ => 0
  | some x =>
    let a := argmin (fun v => -(p v)) U.serial x
    Calc.discounts (g.face F a) a (live (g.partEdges F F U) g.cost) (live U p) p g.cost

def price (F : Finset E) (p : V → ℚ) (v : V) := localPrice g F p (g.block F v) v

theorem localPrice_ok (hu : U ∈ g.parts F) (hf : g.Stable F p)
    (hm : M ⊆ F) (hw : g.Marked M p) : g.TreeOffer F M U p (localPrice g F p U) := by
  unfold localPrice
  cases hx : U.serial.head? with
  | none =>
    have he : U=∅ := by simpa using List.head?_eq_none_iff.mp hx
    exact ((g.nonempty_part hu).ne_empty he).elim
  | some x =>
    let a := argmin (fun v => -(p v)) U.serial x
    have hx' : x ∈ U := mem_serial.mp (List.mem_of_mem_head? (by simp [hx]))
    have hbest := minimum (fun v => -(p v)) U.serial x
    have ha : a ∈ U := hbest.1.elim (fun h => by change a=x at h;rw [h];exact hx') mem_serial.mp
    have he : p a = peak p U := le_antisymm (le_peak _ ha)
      (peak_le (hf.nn _) (fun v hv => neg_le_neg_iff.mp (hbest.2.2 v (mem_serial.mpr hv))))
    obtain ⟨X,h⟩ := Calc.discounts_ok (g.physical_split hu hf ha he hm hw)
    change g.TreeOffer F M U p (Calc.discounts (g.face F a) a
      (live (g.partEdges F F U) g.cost) (live U p) p g.cost)
    refine ⟨?_,?_,?_⟩
    · intro v hv
      refine ⟨h.pos v,?_⟩
      by_cases hx : v ∈ live U p
      · exact h.bound _ hx
      · rw [h.absent v (fun h' => hx (h.winners h'))]
        exact hf.nn _
    · have hb (I : Finset E) : g.bill I = ∑ e ∈ live I g.cost, g.cost e :=
        sum_surviving (fun _ _ => g.nn _)
      rw [← he,hb,hb]
      exact h.total.trans (sum_le_sum_of_subset_of_nonneg (live_sub _ _)
        (fun v _ _ => h.pos v))
    · intro S _ hn
      obtain ⟨R,hr,hb⟩ := return_all h hf.nn hn
      exact ⟨R,hr.trans (live_sub _ _),a,ha,hb⟩


theorem price_ok (hf : g.Stable F p) (hm : M ⊆ F) (hw : g.Marked M p) :
    g.Prices F M p (price g F p) := by
  intro U hu
  apply g.tree_change (localPrice_ok g hu hf hm hw)
  intro v hv
  unfold price
  rw [← (g.eq_of_in_part hu v).mp hv]
end Track
end
end R67.Net
