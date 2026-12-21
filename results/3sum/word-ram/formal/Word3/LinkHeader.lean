import Word3.LinkKernel

/-! Determine both widths and all three record counts on the machine.
Only the private region start (24) and the initial tally (19) are
loaded by the enclosing procedure. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}

def transfer := [(20,40),(25,41),(28,42),(33,43),(36,44)]
def configure (body : Ram.Code) := Ram.Code.seq body (moves transfer)

variable {s : X → Sample α b}

def Configures (C : Context X) (s : X → Sample α b) (body : Ram.Code) (c : ℕ) :=
  ∀ z ≥ c, ∀ x D m, Enough C z x D → C.ready x D m → Ram.Fits D.limit m →
    ∀ base : ℕ, m 24 = (base:ℤ) →
      Achieves D body m (fee (C.n x) z + 87) fun n =>
        Sizes ((s x).rightTab base) ((s x).leftTab base) n ∧
        n 19=m 19 ∧ n 20=(s x).requestsN ∧ Ram.Fits D.limit n ∧
        (∀ i ≥ C.fence x, n i=m i)

theorem Feed.configure_run (h : Feed C s) (low : C.first ≤ 40) :
    ∃ body c, Configures C s body c := by
  let args : List (X → ℤ) := [fun x => (s x).requestsN,fun x => (s x).rightN,
    fun x => (s x).r.width,fun x => (s x).ticketsN,fun x => (s x).l.width]
  obtain ⟨prog,c,hc⟩ := compile_many (fs:=args) 40 low (by
    intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · exact h.targets
    · exact h.right.count
    · exact h.depthR.read
    · exact h.tickets
    · exact h.depthL.read)
  refine ⟨configure prog,c+45,?_⟩
  intro z hz x D m ok hx fit base start
  obtain ⟨y,t,r,ht,rows,keep⟩ := hc z (by omega) x D m ok hx fit
  simp only [args,Writes] at rows
  obtain ⟨h40,h41,h42,h43,h44,_⟩ := rows
  have := ok.size
  have := ok.room
  obtain ⟨u,q,hq,fy⟩ := moves_run (D:=D) transfer (by
    intro q hq
    simp only [transfer,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) (r.safe fit)
  have h19 := keep 19 (.inl (by decide))
  have h24 := (keep 24 (.inl (by decide))).trans start
  refine ⟨_,_,r.seq q,?_,?_,?_,?_,fy,?_⟩
  · simp only [transfer,List.length_cons,List.length_nil] at hq
    omega
  · constructor <;>
      simp [transfer,moved,Ram.set,Sample.rightTab,Sample.leftTab,allot,h24,h41,h42,h43,h44]
  · simp [transfer,moved,Ram.set,h19]
  · simp [transfer,moved,Ram.set,h40]
  · intro i hi
    refine (moved_outside _ _ _ ?_).trans (keep _ (.inr hi))
    intro q hq
    simp only [transfer,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega

end Word3.Probe.Link
