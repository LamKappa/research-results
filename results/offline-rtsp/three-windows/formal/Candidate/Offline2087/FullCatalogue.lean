import Candidate.Offline2087.LocalMethod
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Rent

/-! Remove the comparison-side edge-count restriction entirely. Even
an arbitrarily long legal comparison can be trimmed before analysis.
The menu uses only the number of possible physical labels. -/
variable {C V : Type} [DecidableEq C] [DecidableEq V] {f : Field C V}
    {S : Side V} {P : Post C V} {g : Routes C V} {M N K : Nat} {R : Query C V}

theorem trimmed_total (f : Field C V) (g : Routes C V) : total f (trim g)≤total f g :=
  subsequence (trim_sub g) (fun _ => f.d.pos ..)

theorem cover_all (a : Regular f) (h : Sufficient f targetGamma (capacity f) K R)
    (v : Legal f S P g) (k : P.length≤K) :
    ∃ b∈R S, Fits f S P g b ∧ Attains f g b targetGamma := by
  obtain ⟨b,m,y,z⟩ := h S P (trim g) v.small.valid k (a.shorten g)
  refine ⟨b,m,v.small.trans y,fun i => ?_⟩
  have u := z i
  have t := trim_fees f g i
  have q := Rat.mul_le_mul_of_nonneg_left (trimmed_total f g)
    (show 0≤targetGamma-1 by decide +kernel)
  unfold spentBefore at u ⊢
  grind

theorem full_table (v : Grid f N M) (top : (M:Rat)≤bucket) (K : Nat) :
    ∀ S P g, Legal f S P g → P.length≤K →
      ∃ b∈rows f N M (capacity f) K S, Fits f S P g b ∧ Attains f g b targetGamma :=
  fun _ _ _ => cover_all v.toRegular (universal v top (capacity f) K)
end Offline2087.Blocks
