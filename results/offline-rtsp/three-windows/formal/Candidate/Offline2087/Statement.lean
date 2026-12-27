import Candidate.Offline2087.Physical
import Candidate.WritePublic

/-! Original theorem statement. No oracle string or optimal certificate is on the input tape. -/
namespace Offline2087
open OnlineRTSP
variable {n : Nat}

abbrev Row := Rat × Nat
def schedule (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) :
    List (Fin n) → List Row
  | [] => [(t + d.dist x none,0)]
  | i :: is =>
    let b := max (t + d.dist x (some i)) (r i)
    (b,i.val+1) :: schedule d r (some i) (b+d.work i) is

/-- A service receipt holds the index and actual start time. A final zero index is the depot. -/
inductive Trace (d : Data n) (r : Calendar n) :
    Site n → Rat → List (Fin n) → List Row → Path n → Rat → Prop
  | home (x t) : Trace d r x t [] [(t+d.dist x none,0)] [.move none] (t+d.dist x none)
  | visit {x t b i is rows p stop} (travel : t + d.dist x (some i) ≤ b)
      (released : r i ≤ b) (tail : Trace d r (some i) (b+d.work i) is rows p stop) :
      Trace d r x t (i::is) ((b,i.val+1)::rows)
        (.move (some i) :: .wait b :: .serve i :: p) stop

theorem schedule_trace (d : Data n) (r : Calendar n) (x : Site n) (t : Rat)
    (xs : List (Fin n)) :
    Trace d r x t xs (schedule d r x t xs) (direct d r x t xs) (finish d r x t xs) := by
  induction xs generalizing x t with
  | nil => exact .home x t
  | cons i is ih =>
    simp only [schedule,direct,finish]
    exact .visit (by grind) (by grind) (ih _ _)

def parseEntries : Nat → Bits → List Row × Bits
  | 0, l => ([],l)
  | k+1,l =>
    let u := takeNat l
    let t := takeRat u.2
    let rem := parseEntries k t.2
    ((t.1,u.1) :: rem.1,rem.2)

def readTape (t : Bits) : List Row := (parseEntries (takeNat t).1 (takeNat t).2).1

theorem parse_rows (l : List Row) (rest : Bits) :
    parseEntries l.length (l.flatMap Bit.writeRecord ++ rest) = (l,rest) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons,List.flatMap_cons,Bit.writeRecord,List.append_assoc,
      parseEntries,takeNat_put,takeRat_put,ih]

theorem decode_rows (l : List Row) : readTape (Bit.writePlan l) = l := by
  have h := parse_rows l []
  rw [List.append_nil] at h
  simp only [readTape,Bit.writePlan,takeNat_put,h]

structure Case where
  n : Nat
  inp : Input n

def Case.payload (I : Case) := encodeInput I.inp.d I.inp.r
def Case.total (I : Case) := I.payload.length
abbrev Algorithm := (i : Case) → List (Fin i.n)
def result (f : Algorithm) (i : Case) := readOrder i.inp (f i)
def tickets (f : Algorithm) (i : Case) := schedule i.inp.d i.inp.r none 0 (f i)
def tapeOut (f : Algorithm) (i : Case) := Bit.writePlan (tickets f i)

theorem sameRun (f : Algorithm) (i : Case) :
    Trace i.inp.d i.inp.r none 0 (result f i).order (readTape (tapeOut f i))
      (result f i).actions (result f i).endTime := by
  rw [tapeOut,decode_rows]
  exact schedule_trace .. 

/-- Same executable, same binary input, one polynomial in the actual complete input size. -/
def Implements (f : Algorithm) : Prop :=
  ∃ (machine : Machine) (poly : Poly), ∀ i : Case, ∃ ticks : Nat,
    machine.Sends i.payload ticks (tapeOut f i) ∧ ticks ≤ poly.atN i.total

def Certifies (f : Algorithm) : Prop :=
  ∃ (machine : Machine) (poly : Poly), ∀ i : Case, ∃ ticks : Nat,
    machine.Sends i.payload ticks (tapeOut f i) ∧ ticks ≤ poly.atN i.total ∧
    Trace i.inp.d i.inp.r none 0 (result f i).order (readTape (tapeOut f i))
      (result f i).actions (result f i).endTime ∧
    Valid i.inp (result f i) ∧
    (result f i).endTime ≤ factor * optimum i.inp ∧
    (∀ walk, Feasible i.inp.d i.inp.r walk →
      8000000000 * (result f i).endTime ≤ 16695661739 * elapsed i.inp.d walk)

def FullClaim : Prop := ∃ f : Algorithm, Certifies f

theorem certificate_iff (f : Algorithm) :
    Certifies f ↔ Implements f ∧ ∀ i, Good i.inp (result f i) := by
  constructor
  · rintro ⟨M,p,h⟩
    constructor
    · exact ⟨M,p,fun i => by obtain ⟨t,e,b,_⟩ := h i;exact ⟨t,e,b⟩⟩
    · intro i
      obtain ⟨_,_,_,_,v,b,_⟩ := h i
      exact ⟨v, (cost_equiv ..).mpr b⟩
  · rintro ⟨⟨M,p,h⟩,bound⟩
    refine ⟨M,p,fun i => ?_⟩
    obtain ⟨t,e,b⟩ := h i
    obtain ⟨v,s⟩ := bound i
    refine ⟨t,e,b,sameRun f i,v,(cost_equiv ..).mp s,fun w h' => ?_⟩
    have a : optimum i.inp ≤ elapsed i.inp.d w := OPT_le h'
    grind

end Offline2087
