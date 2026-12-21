import Word3.LinkAll

/-! The level counter, number of masks and number of passes are
computed by the same bounded small-word routines as the key programs. -/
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
namespace Host
open Ram.Relocate

variable {P : X → Panel α b} {x : X} {B s z i j : ℕ}
    {D : Device} {m n : Store} {body : Ram.Code}

def Supplies (C : Context X) (P : X → Panel α b) (body : Ram.Code) (c : ℕ) :=
  ∀ z ≥ c, ∀ x D m, Enough C z x D → C.ready x D m → Ram.Fits D.limit m →
    Achieves D body m (fee (C.n x) z) fun n =>
      n 40 = (((P x).len+1:ℕ):ℤ) ∧ n 41 = 0 ∧ n 42 = 1 ∧
      n 43 = ((2^(P x).len:ℕ):ℤ) ∧ n 44 = (P x).phases

omit [Fact p.Prime] in
theorem supply (h : Source C P) (low : C.first ≤ 40) :
    ∃ body c, Supplies C P body c := by
  let args : List (X → ℤ) := [fun x => ((P x).len+1:ℕ),fun _ => 0,fun _ => 1,
    fun x => (2^(P x).len:ℕ),fun x => (P x).phases]
  obtain ⟨prog,c,hc⟩ := compile_many (fs:=args) 40 low (by
    intro f hf
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · exact h.len.read.add (NatFast.const C 1)
    · exact Fast.const C _
    · exact Fast.const C _
    · exact h.len.capacity 2
    · exact h.phases)
  refine ⟨prog,c,?_⟩
  intro z hz x D m e live fit
  refine (hc z hz x D m e live fit).imp fun n hn => ?_
  simpa only [Writes,args,and_true] using hn.1

def readWord (dst offset : ℕ) := T.assign dst (slot offset)

def loadHeader :=
  Ram.Code.seq (readWord 15 40)
    (.seq (readWord 17 41)
      (.seq (readWord 18 42)
        (.seq (readWord 19 42)
          (.seq (readWord 20 43) (readWord 21 44)))))

omit [Fact p.Prime] in
theorem read_word (r : Runway P C x B s D z)
    (base : m 0 = B) (fit : Safe D B m) (hi : i < 45) (hj : 9 ≤ j) (hu : j ≤ 21) :
    Achieves D (readWord j i) m 84 fun n =>
      n j=m (B+i) ∧ n 0=m 0 ∧ Safe D B n ∧ ∀ k ≥ 9, k ≠ j → n k=m k := by
  have := r.area.space
  have := r.fence
  have := r.top
  have := r.low
  have g := reg (m:=view B m) r.area ⟨base,rfl⟩ fit (by omega : i<s)
  have u := T.assign_ok (i:=j) g.1 (by simp [Temp.span,T,Term.height,slot,Relocate.addr];omega)
    (by omega)
  rw [g.2] at u
  obtain ⟨n,t,run,ht,keep⟩ := u.exec
  have he (k : ℕ) (h : 9 ≤ k) (hk : k ≠ j) : n k=m k :=
    (keep _ (.inr h)).trans (set_ne _ _ hk)
  refine ⟨_,_,run,?_,(keep _ (.inr hj)).trans (set_same ..),
    (keep _ (.inl (by decide))).trans (set_ne _ _ (by omega)),?_,he⟩
  · simp only [slot,Relocate.addr,Term.charge] at ht
    omega
  · intro k
    rw [view,he _ (by omega) (by omega)]
    exact fit k

end Host
end Word3.Probe.Link
