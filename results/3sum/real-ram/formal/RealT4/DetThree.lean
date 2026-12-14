import RealT4.DetFront

noncomputable section
namespace RealT4.Det
open RealT4.Circuit RealT4.Machine RealT4.Scale RealT4.Board RealT4.Schedule

def replies (k : ℕ) (x : Triple) :=
  answerList (height k) (runOn k (tagged x)) (List.range x.2.2.length)

theorem replies_correct {n : ℕ} {x : Triple} (hx : Within n x) :
    Correct x (replies (Scale.scale n) x) :=
  result_correct (semantics (Fits.up (size_fit _).le (tagged_fits hx)))
    (hx.2.2.trans_lt ((size_fit n).trans (size_small _)))

structure Input where
  n : ℕ
  raw : Triple
  sizeOK : Within n raw

def index (i : Input) := Scale.scale i.n
def world : Context Input Triple where
  level i := H i.n
  vol i := rateD (index i)
  data i := i.raw
  w := 0
  valid _ := Random.triple_small _ _

def room : Short world world.vol := ⟨2,fun _ => rateD_short _⟩
theorem input_le (i : Input) : i.n ≤ world.vol i :=
  (size_fit i.n).le.trans (size_d _)
def len : Budget world (fun i => i.n) := (Budget.base world).down input_le
def lengths : Budget world (fun i => i.raw.2.2.length) :=
  len.down (fun i => i.sizeOK.2.2)

def tagInputs : Eval world (fun i => tagged i.raw) :=
  world.use.tagged room (len.down (fun i => i.sizeOK.1)) (len.down (fun i => i.sizeOK.2.1)) lengths

def setUp : Public tagInputs.also index (fun i => tagged i.raw) where
  pos _ := scale_pos _
  shape _ := rfl
  access := tagInputs.also.unit.use.right
  valid i := Fits.up (size_fit _).le (tagged_fits i.sizeOK)
  room := ⟨room.k,room.le⟩
  floor _ := size_d _

def solver : Eval world (fun i => replies (index i) i.raw) := by
  let d := tagInputs.also
  let rs := setUp.deterministic (fun _ => le_rfl)
  let ll : Budget d (fun i => i.raw.2.2.length) := ⟨lengths.k,lengths.le⟩
  let targets : Batch d (fun i => List.range i.raw.2.2.length) :=
    ⟨(d.use.left.right.right.len ll setUp.room).range ll,ll.down (by simp)⟩
  exact tagInputs.extend (rs.reply targets)

abbrev Result := List Answer
def program : Code (ℕ × Triple) Result := solver.code
def exponent := solver.k

theorem run_three {n : ℕ} {x : Triple} (hx : Within n x) :
    Runs (words (H n) exponent) program (H n,x)
      (replies (Scale.scale n) x)
      (bill (H n) (rateD (Scale.scale n)) exponent) :=
  solver.cert ⟨n,x,hx⟩

theorem three_correct {n : ℕ} {x : Triple} (hx : Within n x) :
    Correct x (Machine.run program (H n,x)) := by
  rw [(run_three hx).exact]
  exact replies_correct hx

def oneList (k : ℕ) (l : List ℝ) :=
  Colour.answer l (height k) (fun t => runOn k (Random.dyed l t))
theorem one_correct {k : ℕ} {l : List ℝ} (h : l.length ≤ size k) :
    DistinctCorrect l (oneList k l) :=
  Colour.correct (fun t _ => semantics (Colour.fits_split (fit_label h) t))
    (h.trans (size_small _).le)

structure SingleInput where
  n : ℕ
  raw : List ℝ
  sizeOK : raw.length ≤ n

def singleWorld : Context SingleInput (List ℝ) where
  level i := H i.n
  vol i := rateD (Scale.scale i.n)
  data i := i.raw
  w := 0
  valid _ := by simp

def singleSetup : Uncoloured singleWorld (fun i => Scale.scale i.n) (fun i => i.raw) where
  pos _ := scale_pos _
  shape _ := rfl
  access := singleWorld.unit.use
  valid i := i.sizeOK.trans (size_fit _).le
  room := ⟨2,fun _ => rateD_short _⟩
  floor _ := size_d _

def singleSolver : Eval singleWorld (fun i => oneList (Scale.scale i.n) i.raw) := by
  let f := fun (i : SingleInput) t => runOn (Scale.scale i.n) (Random.dyed i.raw t)
  apply singleSetup.solve f
  intro J Y inst D r e hv env a ha ok
  exact ok.deterministic (fun j => by rw [hv]; exact le_rfl)

def singleProgram : Code (ℕ × List ℝ) Result := singleSolver.code
def singleExponent := singleSolver.k

theorem run_single {n : ℕ} {l : List ℝ} (h : l.length ≤ n) :
    Runs (words (H n) singleExponent) singleProgram (H n,l)
      (oneList (Scale.scale n) l) (bill (H n) (rateD (Scale.scale n)) singleExponent) :=
  singleSolver.cert ⟨n,l,h⟩

end RealT4.Det
