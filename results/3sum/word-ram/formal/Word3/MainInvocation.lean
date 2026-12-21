import Word3.MainCall

/-! The emitter runs only in the declared finite span. The enclosing
computation may reuse the emitter workspace but retains everything
above it and all static selected data. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1900
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
open Probe.Link.Launch
variable {j : Turn T w N K}
variable {a : Index T w N K}

def beginAt (a : Index T w N K) := Setup.ranks (data a)
def length (a : Index T w N K) := span (data a)
def work (a : Index T w N K) := cost (data a)

def Written (a : Index T w N K) (s y : Store) :=
  (J (data a) (carry a)).intact s y ∧
  (J (data a) (carry a)).returnedFixed (Terminal.plan (data a) (carry a))
    (Terminal.work (data a).n (data a).z + K) (f a) (g a) y

theorem pull (T : Routes.Kit κ p m k) (w N K : ℕ) :
    Embeds (loaded T w N K) (stage T w N K) id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.live⟩

theorem invocation (A : Terminal T w (U κ p w)) (N : ℕ) :
    Does (loaded T w N A.K) work
      (Stays (loaded T w N A.K) beginAt length Written) := by
  have e := (input_read T w N A.K).chain (pull T w N A.K)
  apply framed_call (word:=A.eW) (clock:=A.e) (c:=A.body)
    (e.nat (Setup.ranks_read T w))
  · intro a D s h
    exact ⟨front (data a),span_bound (stage_active h.live).good.enter⟩
  · intro a D s r hw hs hv
    obtain ⟨y,t,actual,price,done,intact,_⟩ := emitted A r hw hs hv
    refine ⟨y,t,actual,?_,intact,done⟩
    unfold work cost tick
    exact price

theorem written_shield (h : Stays (loaded T w N K) beginAt length Written a D s y) :
    Shield (parent a) s y := by
  have unchanged : ∀ i, needed (J (data a) (carry a)) i →
      y (Setup.ranks (data a)+i) = s (Setup.ranks (data a)+i) :=
    fun i hi => h.1.1.2 i hi.1
  rintro i (lo|⟨l,(lt|key)|ge⟩)
  · exact h.2 i (.inl lo) (.inl (lo.trans_le (guard_head (parent a))))
  · exact h.2 i (.inr l) (.inl lt)
  · by_cases b : i < Setup.ranks (data a)
    · exact h.2 i (.inr l) (.inl b)
    have e := unchanged (i-Setup.ranks (data a)) key.2
    rwa [Nat.add_sub_of_le (Nat.le_of_not_lt b)] at e
  · exact h.2 i (.inr l) (.inr ge)

theorem translated {x : Instance} {rep : Fin x.c → Fin x.c} {h d : ℕ}
    {F : Columns.Value p h (d+1)} {t : Columns.Job (d+1)} {site b : ℕ}
    (r : Columns.Corrected x rep F t site (Relocate.view b s)) :
    Columns.Corrected x rep F t (b+site) s := by
  intro i hi e
  rw [Nat.add_assoc]
  exact r i hi e

theorem Written.column (h : Written a s (view (parent a) y)) :
    (batch T w N K).current a (output (parent a)) y := by
  have u := h.2
  rw [←same_plan (data a) (carry a),←target_eq (data a)] at u
  have v := job_corrected (data a) (carry a) _ _ (task a) u
  exact translated (b:=Setup.ranks (data a)) (s:=y) v

end Word3.Main
