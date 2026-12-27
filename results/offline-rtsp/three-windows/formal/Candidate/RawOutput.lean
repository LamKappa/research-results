import Candidate.RawInput
import Candidate.Uniform
namespace OnlineRTSP.Stack

def popZero (next : Code) := Code.branch .main .skip next .skip

def rawWrite := Code.loop .main (.branch .main .skip (mark false)
  (popZero (popZero (mark true))))

def writeCost : Bits → Nat
  | [] => 1
  | false::l => 4+writeCost l
  | true::l => 6+writeCost l

theorem write_bound (l : Bits) : writeCost l ≤ 6*l.length+1 := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> rw [writeCost,List.length_cons] <;> omega

theorem raw_write (l b : Bits) :
    Steps rawWrite ⟨pack (bitsTree l),[],b,[],[]⟩ (writeCost l) ⟨[],[],save l b,[],[]⟩ := by
  induction l generalizing b with
  | nil => exact .endZero (l:=[]) rfl
  | cons u l ih =>
    cases u
    · rw [writeCost,show 4+writeCost l=3+writeCost l+1 by omega]
      exact .more (l:=false::pack (bitsTree l)) rfl
        (.no (l:=pack (bitsTree l)) rfl (.seq (.put _ _ _) (.put _ _ _))) (ih _)
    · rw [writeCost,show 6+writeCost l=5+writeCost l+1 by omega]
      exact .more (l:=true::false::false::pack (bitsTree l)) rfl
        (.yes (l:=false::false::pack (bitsTree l)) rfl
         (.no (l:=false::pack (bitsTree l)) rfl
          (.no (l:=pack (bitsTree l)) rfl (.seq (.put _ _ _) (.put _ _ _))))) (ih _)

def finalWrite := Code.seq (.put .buf false) (.seq rawWrite (unwind true))

theorem output_bits (l : Bits) :
    Steps finalWrite (clean l) (1+(writeCost l+unwindTime true l)) ⟨[],[],[],[],l⟩ := by
  have m := unwind_full true l
  simp only [putRaw,ite_true,List.append_nil] at m
  exact .seq (.put _ _ _) (.seq (raw_write l [false]) m)

def compile (d : Code) := emit (.seq initial (.seq d finalWrite))

theorem complete {d : Code} {input output : Bits} {t : Nat}
    (h : Trans d (bitsTree input) (bitsTree output) t) :
    ∃ steps, (compile d).Sends input steps output ∧
      steps ≤ 11*input.length+12*output.length+t+11 := by
  have z := h [] [] [] [] []
  simp only [List.append_nil] at z
  refine ⟨_,emit_sends (.seq (load_raw input) (.seq z (output_bits output))),?_⟩
  have := unwind_bound false input;have := unwind_bound true output
  have := write_bound output
  omega

theorem PT.compiled {I : Type} {n : I → Nat} {input output : I → Bits}
    (h : PT n (fun i => bitsTree (input i)) (fun i => bitsTree (output i))) :
    ∃ (vm : Machine) (q : Poly), ∀ i, ∃ steps,
      vm.Sends (input i) steps (output i) ∧ steps ≤ q.atN (n i) := by
  obtain ⟨d,p,h⟩ := h
  refine ⟨compile d,12*p+11,fun i => ?_⟩
  obtain ⟨t,z,b⟩ := h i
  dsimp only at b
  obtain ⟨k,m,w⟩ := complete z
  refine ⟨k,m,?_⟩
  change _ ≤ 12*p.atN (n i)+11
  have := (tree_width (input i)).1;have := (tree_width (output i)).1
  omega

structure Query (k : Nat) where
  n : Nat
  data : Data n
  seed : Seed k
  raw : Calendar n
  valid : Valid raw
  j : Nat
  time : Rat
  wakeup : Clock raw j time

variable {k : Nat}

def Query.msg (u : Query k) := publicInput u.data u.seed u.time (Released u.raw u.time)
def Query.reply (u : Query k) (p : Policy k) :=
  commandBits u.time (preview (p u.data u.seed) u.time (Released u.raw u.time))

def FeasibleProgram (p : Policy k) :=
  PT (fun u : Query k => u.msg.length) (fun u => bitsTree u.msg)
    (fun u => bitsTree (u.reply p))

theorem FeasibleProgram.realize {p : Policy k} (h : FeasibleProgram p) :
    ∃ (vm : Machine) (q : Poly), Implements vm p q := by
  obtain ⟨vm,q,h⟩ := PT.compiled h
  exact ⟨vm,q,fun {_} d s r v j t c => h ⟨_,d,s,r,v,j,t,c⟩⟩

theorem deterministic_code {p : Policy 0} (g : CoreD p) (h : FeasibleProgram (normalized p)) :
    DeterministicTheorem := by
  obtain ⟨_,_,r⟩ := h.realize;exact combine_D g r

theorem randomized_code {p : Policy 256} (g : CoreR p) (h : FeasibleProgram (normalized p)) :
    RandomizedTheorem := by
  obtain ⟨_,_,r⟩ := h.realize;exact combine_R g r

end OnlineRTSP.Stack
