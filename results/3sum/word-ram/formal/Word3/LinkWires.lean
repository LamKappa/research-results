import Word3.LinkEnvelope

/-! Binding the weighted caller contract to the adjacent private
matrix and directory. The weights and all intermediate cells from
the rank assembly stay live below B. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

variable {U : ℕ}

namespace Sheet
variable {x : Sheet p m W U} {D : Device} {mem : Store} {next : Bool}

variable {s : ℕ}

def start (m : Store) :=
  Ram.set (Link.moved m Task.save) 0 (Link.moved m Task.save (Task.H+34))

def prologue := Ram.Code.seq (Link.moves Task.save) (.atom (.copy 0 (Task.H+34)))
def wrap (code : Ram.Code) := Ram.Code.seq prologue (.seq code (Link.moves Task.restore))

theorem start_same (y : Store) {i : ℕ} (hi : 38 ≤ i) : start y i=y i := by
  unfold start
  rw [set_ne _ _ (by omega)]
  apply moved_outside
  intro a h
  simp only [Task.save,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega

theorem restored (y : Store) {i : ℕ} (hi : 9 ≤ i) :
    Link.moved y Task.restore i=y i := by
  apply moved_outside
  intro a h
  simp only [Task.restore,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega

theorem before (h : tag b x mem) (cur : mem 6 = x.task.j)
    (hs : x.base ≤ D.words) (fit : Ram.Fits D.limit mem) :
    ∃ t, Run D.input D.length D.words D.limit prologue mem (start mem) t ∧ t ≤ 120 ∧
    Host.point x.base s D (ctx b W U) x (start mem) ∧ start mem 0=x.base ∧
    Ram.Fits D.limit (start mem) ∧ ∀ i, x.task.J.static i → Link.moved mem Task.save i=mem i := by
  have := x.task.areas
  have := x.lo
  have := x.high
  have hH0 : 60 ≤ Task.H := by unfold Task.H;omega
  have hH : 38 ≤ Task.H+34 := by unfold Task.H;omega
  obtain ⟨_,_,_,_,_,_,keep⟩ := Task.before_call (q:=s) (D:=D) h.1 cur
  obtain ⟨t,r,c,f⟩ := moves_run (D:=D) Task.save (by
    intro a h
    simp only [Task.save,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) fit
  have run : Run D.input D.length D.words D.limit (.atom (.copy 0 (Task.H+34)))
      (Link.moved mem Task.save) (start mem) 16 :=
    .atom ⟨by omega,by unfold Task.H;omega⟩ (f _)
  have e (i : ℕ) (h : x.task.J.static i) : start mem i=mem i :=
    (set_ne _ _ (by have := x.task.bounds h;omega)).trans (keep _ h)
  have lv : start mem 14=x.task.j := by simp [start,Link.moved,Task.save,Ram.set,cur]
  have lo : x.task.J.tmp ≤ x.base := by omega
  have t9 : x.task.J.tmp ≤ x.base-9+9 := by omega
  refine ⟨_,r.seq run,?_,⟨⟨t9,lv,mem,h.1,?_⟩,by change x.base ≤ x.base-9+9;omega,?_,?_,?_⟩,
    ?_,run.safe f,keep⟩
  · simp only [Task.save,List.length_cons,List.length_nil] at c
    omega
  · intro i hi
    change start mem (9+(i-9))=mem i
    rw [Nat.add_sub_of_le (x.task.bounds hi).1]
    exact e i hi
  · change start mem (9+(Task.H+33-9))=x.location
    rw [Nat.add_sub_of_le (by omega),start_same _ (by omega),h.2.1]
  · intro a ha
    change start mem (9+(x.location+primaryIndex x.task.J.x.A a-9))=_
    rw [Nat.add_sub_of_le (by omega),start_same _ (by omega)]
    exact h.2.2.2.1 _ ha
  · intro b hb
    change start mem (9+(x.location+(x.task.J.x.a+primaryIndex x.task.J.x.B b)-9))=_
    rw [Nat.add_sub_of_le (by omega),start_same _ (by omega)]
    exact h.2.2.2.2 _ hb
  · have hv := start_same mem hH
    unfold start at hv ⊢
    rw [set_ne _ _ (by omega)] at hv
    exact (set_same ..).trans (hv.trans h.2.2.1)

theorem after {y : Store} (k : Host.quiet x.base s (start mem) y)
    (keep : ∀ i, x.task.J.static i → Link.moved mem Task.save i=mem i) :
    x.task.J.intact mem (Link.moved y Task.restore) ∧
      ∀ i, x.task.J.tmp ≤ i → i<x.base ∨ x.base+s ≤ i → Link.moved y Task.restore i=mem i := by
  have := x.task.areas
  have := x.lo
  have := x.high
  have e : Host.quiet x.task.J.tmp (x.base+s) (Link.moved mem Task.save) y :=
    fun i hi h h1 => (k _ hi h (by omega)).trans (set_ne _ _ (by omega))
  refine ⟨Task.after_call e keep,?_⟩
  intro i hi ht
  exact (restored _ (by omega)).trans ((k _ (by omega) (.inr (by omega)) ht).trans
    (start_same _ (by omega)))

end Sheet
end Word3.Probe.Link.Launch
