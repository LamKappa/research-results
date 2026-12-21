import Word3.MainTurn
import Word3.RankSelectionRun
import Word3.LinkTerminalRun

/-! Bind the selector to one fixed instruction tree. Its word, clock
and input-size constants are chosen independently of the carry. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 940
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 185000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
open Probe.Link.Launch
variable {j : Turn T w N K}

structure Picker (T : Routes.Kit κ p m k) (w : ℕ) where
  code : Code
  d : ℕ
  e : ℕ
  N : ℕ
  run : ∀ (x : Prepare.Data T w) (q : Mask x) (W : ℕ) (y : Store), N ≤ x.n →
      (x.n+2)^d ≤ W → (Setup.job x q).Given y → Stored x q y → Ram.Fits W y →
      ∃ out t, Run (x.inst.tape x.n) (inputWords x.n) (x.z^26606000) W code y out t ∧
        t ≤ charge x.n (x.z^29369650) e ∧ Setup.Selection.Result x q W y out

theorem picker (T : Routes.Kit κ p m k) (w : ℕ) : Nonempty (Picker T w) := by
  obtain ⟨code,d,e,n₀,h⟩ := Setup.Selection.compile T w
  exact ⟨code,d,e,n₀,h⟩

def view (j : Turn T w N K) := Relocate.view (Setup.ranks j.x)

structure Sent (j : Turn T w N K) (D : Device) (s : Store) : Prop where
  enter : Enter j D s
  input : (J j.x j.q).Given (view j s)
  coeff : Stored j.x j.q (view j s)

theorem Sent.stable (r : Sent j D s) (h : Keep s y 20 (Setup.front j.x)) :
    Sent j D y := by
  have u : (J j.x j.q).unchanged (view j s) (view j y) :=
    fun _ _ => h _ (.inr ((front j.x).trans (Nat.le_add_right ..)))
  exact ⟨r.enter.stable h,Job.Given.move (Setup.job_valid _ _) r.input u,r.coeff.move u⟩

def sent (T : Routes.Kit κ p m k) (w N K : ℕ) : Context (Turn T w N K) where
  n j := j.x.n
  first := 20
  fence j := Setup.front j.x
  ready := Sent
  stable := Sent.stable

theorem sentBack (T : Routes.Kit κ p m k) (w N K : ℕ) :
    Embeds (sent T w N K) (Setup.source T w) (fun j => j.x) :=
  ⟨fun _ => rfl,(by decide : 18 ≤ 20),fun _ => rfl,fun h => h.enter.live.1⟩

structure Product (x : Prepare.Data T w) (q : Mask x) (s : Store) : Prop where
  reg : ∃ W, (J x q).Regions (unit x) W
  fixed : Fixed x q s

end Word3.Main
