import RealT4.Input

noncomputable section
namespace RealT4.Random
open RealT4.Circuit RealT4.Ordered RealT4.Board RealT4.Machine RealT4.Scale RealT4.Probability

def replies (k : ℕ) (x : Triple) (s : Tape) :=
  answerList (height k) (runOn k (tagged x) s) (List.range x.2.2.length)

theorem replies_correct {n : ℕ} {x : Triple} (hx : Within n x) (s : Tape) :
    Correct x (replies (Scale.scale n) x s) :=
  result_correct (semantics (Fits.up (size_fit _).le (tagged_fits hx)) s)
    (hx.2.2.trans_lt ((size_fit n).trans (size_small _)))

/-- Scenario indices are proof variables, never program inputs. -/
structure Input where
  n : ℕ
  raw : Triple
  tape : Tape
  sizeOK : Within n raw
  fair : tape ∈ tapes (height (Scale.scale n)) (rounds (height (Scale.scale n)))

def index (i : Input) := Scale.scale i.n
def volume (i : Input) := budget (index i) (tagged i.raw) i.tape

theorem triple_small (m : ℕ) (x : Triple) : InputOK m x := by simp
theorem tape_small (m : ℕ) (s : Tape) : InputOK m s := by simp

def world : Context Input (Triple × Tape) where
  level i := height (index i)
  vol := volume
  data i := (i.raw,i.tape)
  w := 0
  valid _ := ⟨triple_small _ _,tape_small _ _⟩

def room : Short world world.vol := ⟨6,fun _ => short _ _ _⟩
theorem input_le (i : Input) : i.n ≤ world.vol i :=
  ((size_fit i.n).le.trans (size_r _)).trans (floor _ _ _)
def len : Budget world (fun i => i.n) := (Budget.base world).down input_le
def lengths : Budget world (fun i => i.raw.2.2.length) :=
  len.down (fun i => i.sizeOK.2.2)

def tagInputs : Eval world (fun i => tagged i.raw) :=
  world.use.left.tagged room (len.down (fun i => i.sizeOK.1)) (len.down (fun i => i.sizeOK.2.1)) lengths

def setUp : Public tagInputs.also index (fun i => tagged i.raw) where
  pos _ := scale_pos _
  shape _ := rfl
  access := tagInputs.also.unit.use.right
  valid i := Fits.up (size_fit _).le (tagged_fits i.sizeOK)
  room := ⟨room.k,room.le⟩
  floor _ := (size_r _).trans (Random.floor _ _ _)

/-- This definition constructs the uniform solving program. All state restoration,
including one output per original target occurrence, takes place in this run. -/
def solver : Eval world (fun i => replies (index i) i.raw i.tape) := by
  let d := tagInputs.also
  let rs := setUp.random d.unit.use.left.right (fun i => i.fair) (fun _ => le_rfl)
  let ll : Budget d (fun i => i.raw.2.2.length) := ⟨lengths.k,lengths.le⟩
  let targets : Batch d (fun i => List.range i.raw.2.2.length) :=
    ⟨(d.use.left.left.right.right.len ll setUp.room).range ll,ll.down (by simp)⟩
  exact tagInputs.extend (rs.reply targets)

abbrev Result := List Answer
def program : Code (ℕ × Triple × Tape) Result := solver.code
def exponent := solver.k

theorem run_three {n : ℕ} {x : Triple} (hx : Within n x) {s : Tape}
    (hs : s ∈ tapes (height (Scale.scale n)) (rounds (height (Scale.scale n)))) :
    Runs (words (height (Scale.scale n)) exponent) program (height (Scale.scale n),x,s)
      (replies (Scale.scale n) x s)
      (bill (height (Scale.scale n)) (budget (Scale.scale n) (tagged x) s) exponent) :=
  solver.cert ⟨n,x,s,hx,hs⟩

theorem solve_three {n : ℕ} {x : Triple} (hx : Within n x) {s : Tape}
    (hs : s ∈ tapes (height (Scale.scale n)) (rounds (height (Scale.scale n)))) :
    Correct x (Machine.run program (height (Scale.scale n),x,s)) := by
  rw [(run_three hx hs).exact]
  exact replies_correct hx s

end RealT4.Random
