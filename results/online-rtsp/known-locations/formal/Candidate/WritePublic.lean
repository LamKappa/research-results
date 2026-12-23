import Candidate.ReadPublic
namespace OnlineRTSP.Bit
open Stack

variable {A : Type}
theorem drop_marker (l : List A) (p : A → Bool) :
    l.drop (countMarker (l.map p)).1=l.dropWhile p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a
    · simp [e,countMarker,List.dropWhile]
    · simp [e,countMarker,List.dropWhile,ih]

theorem drop_map {B : Type} (f : A → B) (l : List A) (p : B → Bool) :
    (l.map f).dropWhile p=(l.dropWhile (fun i => p (f i))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p (f a) <;> simp [List.dropWhile,e,ih]

variable {I : Type} {n : I → Nat} {s : I → Expr} {k m : Nat}
theorem Ready.dropWhile [Codec A] {l : I → List A}
    (h : Ready n s l) (p : I → A → Bool)
    (step : ∀ {z : Member l → Expr},
      Ready (fun j => n j.i) z (fun j => j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => p j.i j.a)) :
    Ready n s (fun i => (l i).dropWhile (p i)) :=
  (h.drop (h.mapWith p step).marker.fst).same (fun i => drop_marker (l i) (p i))

def flatAction (r : Record (Act m)) := (r.atTime,tagAct r.item)
def entries (w : Log m) := w.map flatAction

theorem later_entries (t : Rat) (w : Log m) :
    (entries w).dropWhile (fun x => decide (x.1<t))=entries (later t w) :=
  drop_map flatAction w (fun x => decide (x.1<t))

def writeRecord (v : Rat × Nat) := putNat v.2++putRat v.1
def writePlan (l : List (Rat × Nat)) := putNat l.length++l.flatMap writeRecord

theorem write_eq (w : Log m) : writePlan (entries w)=putLog w := by
  simp only [writePlan,entries,List.length_map,List.flatMap_map,putLog];rfl

theorem Ready.writePlan {l : I → List (Rat × Nat)} (data : Ready n s l) :
    Ready n s (fun i => Bit.writePlan (l i)) :=
  data.length.putNat.append (data.flatMap (f:=fun _ => writeRecord)
    (fun t _ => t.snd.putNat.append t.fst.putRat))

def CompletePlan (p : Policy k) :=
  Seen (fun u : Query k => entries (p u.data u.seed (calendar u)))

theorem program_commands {p : Policy k} (h : CompletePlan p) : FeasibleProgram p := by
  have t := Ready.fst (timestamp k)
  have part := Ready.dropWhile h (fun i x => decide (x.1 < i.time))
    (fun act reader => act.fst.ratLt (t.inMap reader))
  have full := (Ready.putRat (bell k)).append part.writePlan
  have result : Seen (fun u => Query.reply (k:=k) u p) := by
    apply full.same
    intro i
    rw [later_entries,write_eq]
    rfl
  exact result

theorem ready_D {p : Policy 0} (h : CoreD p) (t : CompletePlan (normalized p)) :
    DeterministicTheorem := deterministic_code h (program_commands t)

theorem ready_R {p : Policy 256} (h : CoreR p) (t : CompletePlan (normalized p)) :
    RandomizedTheorem := randomized_code h (program_commands t)

end OnlineRTSP.Bit
