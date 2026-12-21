import Word3.EmitCall

/-! An installed layout determines the output sites. The instruction
tree below makes no use of the projected labels except via reads in
this very execution. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Emission
open Probe Probe.Axes Ram Probe.Link Probe.Link.Launch
variable {κ p m k W U : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {r y : Store} {s K : ℕ}
open Rank.Deploy
variable {Z : Panel.Engine T} {x : Stage T W U} {mem : Store}

def full (P : Program Z W U) (K : ℕ) := Sheet.wrap (Host.translate (kernel P K))

theorem emit (P : Program Z W U)
    (fence : x.task.F=K) (hk : need P ≤ K) (hK : K ≤ (x.J.n+2)^W)
    (h : x.Ready mem) (hs : D.words ≤ D.limit)
    (arena : x.sh.base+K+x.dense.z^26604804 ≤ D.words)
    (hw : (x.J.n+2)^P.degree ≤ D.limit)
    (fit : Ram.Fits D.limit mem) :
    Achieves D (full P K) mem (charge x.J.n x.dense.units (P.power+10))
      fun y => x.Kept mem y ∧ x.Written (x.sh.base+K) y := by
  let s := K+x.dense.z^26604804
  let B := x.sh.base
  have order := x.task.areas
  have hlow : x.task.J.tmp ≤ x.sh.location := x.sh.lo
  have h₁ := x.sh.high
  have hb : 9 ≤ B := by unfold B;omega
  have sq : B+s ≤ D.words := by unfold s B;rw [←Nat.add_assoc];exact arena
  have high : s ≤ D.limit := (Nat.le_add_left s B).trans (sq.trans hs)
  obtain ⟨t,rp,cp,hctx,h0,f0,r⟩ :=
    begin_run (s:=s) (D:=D) h (by omega) fit
  let localD := Host.localDev D B s (Sheet.start mem)
  have g : x.Input localD := hctx
  have f : Fits D.limit (Relocate.view B (Sheet.start mem)) := fun i => f0 (B+i)
  obtain ⟨y,a,run,ha,data,_⟩ := local_run P x fence hk hK g le_rfl high hw f
  have area : Relocate.Area D B s := ⟨hb,sq,hs⟩
  obtain ⟨z,b,rz,cz,_,view,eq,fitz⟩ := Host.call area h0 f0 run
  have quiet : Host.quiet B s (Sheet.start mem) z := fun i hi _ => eq i hi
  obtain ⟨u,ru,cu,_⟩ := moves_run (D:=D) Task.restore (by
    intro i hi
    simp only [Task.restore,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) fitz
  obtain ⟨intact,rest⟩ := Sheet.after (x:=x.sh) quiet r
  refine ⟨_,_,rp.seq (rz.seq ru),?_,⟨intact,fun i l h₀ => rest i l (.inl h₀)⟩,?_⟩
  · have ct : u ≤ 86 := by simpa [Task.restore] using cu
    apply le_trans _ (more x.J.n x.dense.units P.power)
    unfold localTime at ha
    omega
  · intro c hc g t
    have v := data c hc g t
    rw [Sheet.restored _ (by omega),Nat.add_assoc]
    change Relocate.view B z _ = _
    rw [view]
    exact v

theorem make (T : Routes.Kit κ p m k) (W U : ℕ) : Nonempty (Launch.Engine T W U) := by
  obtain ⟨Z⟩ := Panel.equip T
  obtain ⟨P⟩ := compile Z W U
  exact ⟨need P,Nat.le_add_left ..,P.degree,P.power+10,full P,emit P⟩

end Word3.Emission
