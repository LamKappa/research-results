import Candidate.Offline2087.Rotation
import Candidate.Offline2087.PhaseArea

/-! Each incoming test concerns the same physical occurrence and the same
shift. This includes the wrap breakpoint and both ends of the rear arc. -/
namespace Offline2087.Circle
open OnlineRTSP Offer
open Tail (a t₀ d)

def rear (w : Rat) := decide (d≤w ∧ w<a)
def early (w : Rat) := decide (0≤w ∧ w<t₀)
def onTime (σ w : Rat) := decide (σ ≤ w) && (early w || rear w)
def leftEnd (σ : Rat) := min t₀ σ
def rightEnd (σ : Rat) := min a (max d σ)
def labelCuts (σ : Rat) := [t₀,a,d,leftEnd σ,rightEnd σ]
def boardCuts (H : Rat) (P : List Rat) (u : List Slot) :=
  cuts H P (u.flatMap (fun s => labelCuts s.clock))

theorem outside_test {σ w : Rat} (p : 0≤σ) :
    (if !(onTime σ w) then (1:Rat) else 0) =
      1-((if decide (leftEnd σ≤w ∧ w<t₀) then 1 else 0)+
         (if decide (rightEnd σ≤w ∧ w<a) then 1 else 0)) := by
  have z : t₀≤d ∧ d≤a := by decide +kernel
  unfold onTime early rear leftEnd rightEnd
  grind

theorem left_width (σ : Rat) :
    t₀-leftEnd σ=max (t₀-σ) 0 := by unfold leftEnd;grind
theorem right_width (σ : Rat) :
    a-rightEnd σ=max (a-max d σ) 0 := by unfold rightEnd;grind

theorem insufficient {H p σ : Rat} (pos : 0<H) (big : a≤H)
    (u : 0 ≤ σ) (v : 0≤p) (w : p≤H) {l : List Rat}
    (cs : ∀ x ∈ labelCuts σ, breaks H p x ⊆ l) (i : Nat) :
    (random H pos l).prob (fun t => !(onTime σ (atPhase H p t))) = basic i H σ := by
  have std : 0≤t₀ ∧ t₀≤d ∧ d≤a := by decide +kernel
  have e := interval pos v w (x:=leftEnd σ) (y:=t₀)
    (by unfold leftEnd;grind) (by unfold leftEnd;grind) (by grind)
    (cs _ (by simp [labelCuts])) (cs _ (by simp [labelCuts]))
  have r := interval pos v w (x:=rightEnd σ) (y:=a)
    (by unfold rightEnd;grind) (by unfold rightEnd;grind) big
    (cs _ (by simp [labelCuts])) (cs _ (by simp [labelCuts]))
  let μ := random H pos l
  unfold Mix.prob
  have k (t : Cell) := outside_test (w:=atPhase H p t) u
  rw [μ.agree (fun t _ => k t),avg_sub,Mix.const,Mix.add]
  unfold Mix.prob at e r
  rw [e,r,left_width,right_width,basic]
  simp only [Rat.div_def];grind

theorem rear_miss {H p σ : Rat} (pos : 0<H) (big : a≤H)
    (v : 0≤p) (w : p≤H) {l : List Rat}
    (cs : ∀ x ∈ labelCuts σ, breaks H p x ⊆ l) :
    (random H pos l).prob (fun t => !(rear (atPhase H p t))) = last H := by
  have k := interval pos v w (x:=d) (y:=a) (by decide +kernel)
    (by decide +kernel) big (cs _ (by simp [labelCuts])) (cs _ (by simp [labelCuts]))
  let μ := random H pos l
  have h (t : Cell) : (if !(rear (atPhase H p t)) then (1:Rat) else 0)=
      1 - (if rear (atPhase H p t) then 1 else 0) := by grind
  unfold Mix.prob
  rw [μ.agree (fun t _ => h t),avg_sub,Mix.const]
  unfold Mix.prob at k
  rw [last]
  exact congrArg (fun v => 1-v) k

theorem label_in {H p : Rat} {P : List Rat} {u : List Slot} {s : Slot}
    (m : p ∈ P) (k : s ∈ u) : ∀ x ∈ labelCuts s.clock,
      breaks H p x ⊆ boardCuts H P u :=
  fun _ v => cut_subset m (List.mem_flatMap.mpr ⟨_,k,v⟩)
end Offline2087.Circle
