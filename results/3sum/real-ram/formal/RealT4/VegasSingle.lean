import RealT4.PaintPrice

noncomputable section
namespace RealT4.Random
open RealT4.Circuit RealT4.Ordered RealT4.Board RealT4.Machine RealT4.Scale
open RealT4.Schedule RealT4.Probability RealT4.Colour

structure SingleInput where
  n : ℕ
  raw : List ℝ
  tape : Tape
  sizeOK : raw.length ≤ n
  fair : tape ∈ choices n

def singleWorld : Context SingleInput (List ℝ × Tape) where
  level i := H i.n
  vol i := expense (Scale.scale i.n) i.raw i.tape
  data i := (i.raw,i.tape)
  w := 0
  valid _ := by simp

def singleSetup : Uncoloured singleWorld (fun i => Scale.scale i.n) (fun i => i.raw) where
  pos _ := scale_pos _
  shape _ := rfl
  access := singleWorld.unit.use.left
  valid i := i.sizeOK.trans (size_fit _).le
  room := ⟨19,fun _ => paid_short _ _ _⟩
  floor _ := (size_r _).trans (paid_floor _ _ _)

def singleSolver : Eval singleWorld
    (fun i => oneList (Scale.scale i.n) i.raw i.tape) := by
  let f := fun (i : SingleInput) t => runOn (Scale.scale i.n) (dyed i.raw t) i.tape
  apply singleSetup.solve f
  intro J Y inst D r e hv env a ha ok
  have hs : ∀ j, (r j).tape ∈ tapes (D.level j) (rounds (D.level j)) := by
    intro j; rw [e]; exact (r j).fair
  have hb : ∀ j, budget (Scale.scale (r j).n) (dyed (r j).raw (a j)) (r j).tape ≤ D.vol j := by
    intro j; rw [hv];exact paid_each (k:=Scale.scale (r j).n) (ha j)
  exact ok.random env.right hs hb

def singleProgram : Code (ℕ × List ℝ × Tape) Result := singleSolver.code
def singleExponent := singleSolver.k

theorem run_single {n : ℕ} {l : List ℝ} (h : l.length ≤ n) {s : Tape} (hs : s ∈ choices n) :
    Runs (words (H n) singleExponent) singleProgram (H n,l,s)
      (oneList (Scale.scale n) l s)
      (bill (H n) (expense (Scale.scale n) l s) singleExponent) :=
  singleSolver.cert ⟨n,l,s,h,hs⟩

theorem list_cells {n : ℕ} {l : List ℝ} (h : l.length ≤ n) :
    cells l ≤ 5+6*n := by
  rw [cells_list _ (c:=1) (by intros; simp)]
  omega

/-- One list. The three indices are pairwise distinct. A separate
answer is returned for each possible third position. Tapes are shared across
the 24·H² calls. The estimate uses linearity, with no independence assumption
between those calls. -/
theorem single_las_vegas :
    ∃ w b : ℕ, ∀ n (l : List ℝ), l.length ≤ n →
      VegasAt singleProgram DistinctCorrect n l w b := by
  refine ⟨widthFor 19 singleExponent,squareFor 10 singleExponent,?_⟩
  intro n l h
  have hl := h.trans (size_fit _).le
  have price : total (choices n) (expense (Scale.scale n) l) ≤
      (choices n).length*(2*(rateR (Scale.scale n)+1)*slow (H n) 10) := paid_expectation hl
  exact vegas (out:=oneList (Scale.scale n) l) (list_cells h) (by simp)
    (fun s _ => ((size_fit _).le.trans (size_r _)).trans (paid_floor _ _ s))
    (fun _ _ => paid_short _ _ _) price (fun _ hs => run_single h hs)
    (fun _ _ => one_correct hl _)

end RealT4.Random
