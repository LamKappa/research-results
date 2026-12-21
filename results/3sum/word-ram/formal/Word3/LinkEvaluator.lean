import Word3.LinkGrid
import Word3.RankScanRam

/-! A complete second-gate evaluator on the deployed rank workspace.
There is a separate starting-score program for the current prefix and
one for the extension by a menu row. Slot zero and all live caller data
refer to the same execution as the proved word, time and space bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable {x : Task p m W} {D : Device} {y : Store} {q i : ℕ}

abbrev Engine (b : Orbit.Fixed p (25*m)) (W : ℕ) (next : Bool)
    (hb : Axes.Ready b) :=
  Host.Program (ctx b W) (fun x => x.table b next) (positive_batches hb.certified)

theorem compile (b : Orbit.Fixed p (25*m)) (W : ℕ) (next : Bool) (hb : Axes.Ready b) :
    Nonempty (Engine b W next hb) :=
  Host.compile (source b W next) (by change 0 ≤ 40;decide) (quiet b W)
    (positive_batches hb.certified)

def ticks (n z e : ℕ) := (z^29369407+1)*fee n e+191

variable {next : Bool} {z : ℕ} {hb : Axes.Ready b}

def evaluation (g : Engine b W next hb) (n z : ℕ) : Rank.ScanRam.Evaluation :=
  ⟨wrap g.code,fun _ => ticks n z g.exponent⟩

def word (g : Engine b W next hb) := g.K + (wrap g.code).size

theorem evaluated (g : Engine b W next hb) (grid : Grid p m x.a z)
    (input : Axes.Input x.J.D z) (size : x.length next ≤ tailRows p m x.a)
    (chosen : x.F = g.K)
    (room : x.J.tmp + (g.K + z^26604804) ≤ D.words) (hw : D.words ≤ D.limit)
    (width : (x.J.n+2)^word g ≤ D.limit)
    (live : Permanent b x y) (fit : Ram.Fits D.limit y) (h6 : y 6 = x.j) :
    (wrap g.code).size ≤ D.limit ∧
    Achieves D (wrap g.code) y (ticks x.J.n z g.exponent) fun n =>
      n 0 = x.reportValue b next ∧ Frame x y n ∧ Ram.Fits D.limit n ∧
      ∀ i ≥ x.J.tmp + (g.K + z^26604804), n i=y i := by
  let S := g.K + z^26604804
  have hw' := x.areas
  have lo : 38 ≤ x.J.tmp := by omega
  have less : g.K ≤ word g := Nat.le_add_right _ _
  have rw : Host.Runway (fun x => x.table b next) (ctx b W) x x.J.tmp S D g.K :=
    ⟨⟨by omega,room,hw⟩,lo,g.min.trans_eq chosen.symm,chosen.ge,
      chosen.le.trans (Nat.le_add_right _ _),
      (raised (size_two _) less).trans width,fun _ _ h => stable le_rfl h⟩
  have bound : (wrap g.code).size ≤ D.limit :=
    (Ram.fixed (size_two x.J.n) _).trans
      ((raised (size_two _) (Nat.le_add_left _ g.K)).trans width)
  refine ⟨bound,?_⟩
  obtain ⟨t₁,r₁,c₁,f₁⟩ := moves_run (D:=D) save (by
    intro a h
    simp only [save,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) fit
  obtain ⟨init,h0,_,_,_,_,before⟩ := before_call (q:=S) (D:=D) live h6
  obtain ⟨u,t₂,r₂,c₂,ans,_,keep⟩ := g.run chosen rw init h0 (fun i => f₁ (x.J.tmp+i))
    (space grid hb input size _)
  obtain ⟨t₃,r₃,c₃,f₃⟩ := moves_run (D:=D) restore (by
    intro a h
    simp only [restore,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) (r₂.safe f₁)
  refine ⟨_,_,r₁.seq (r₂.seq r₃),?_,?_,after_call keep before,f₃,?_⟩
  · have h := c₂.trans (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (intensity grid hb input size) 1))
    change t₂ ≤ (z^29369407+1)*fee x.J.n g.exponent at h
    simp only [save,restore,List.length_cons,List.length_nil] at c₁ c₃
    unfold ticks;omega
  · rw [←reports x b next]
    simp only [restore,Link.moved,Ram.set,Nat.reduceEqDiff,ite_true,ite_false]
    exact ans
  · intro i hi
    have cut : x.J.tmp+S ≤ i := hi
    have k := keep i (by omega) (.inr (by omega)) (.inr cut)
    rw [moved_outside restore u i (by
      intro a h
      simp only [restore,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega),k]
    exact moved_outside save y i (by
      intro a h
      simp only [save,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega)

end Task
end Word3.Probe.Link.Launch
