import RealT4.SeqCompiler

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine
variable {I X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z]
  {C : Context I X} {v : I → ℕ → Y} {n : I → ℕ}

/-- Every state consumed by an iteration has a fixed scalar width. This is
a proof obligation even when the loop body itself is implementable. -/
structure StateOK (C : Context I X) (n : I → ℕ) (v : I → ℕ → Y) where
  k : ℕ
  safe : ∀ i j, j < n i → InputOK (words (C.level i) k) (v i j)

abbrev Turns {I : Type} (n : I → ℕ) := {p : I × ℕ // p.2 < n p.1}

def Eval.rounds (f : Eval C n) (s : StateOK C n v) (r : I → ℕ) :
    Context (Turns n) (X × ℕ × Y) where
  data := fun p => (C.data p.val.1,p.val.2,v p.val.1 p.val.2)
  level := fun p => C.level p.val.1
  vol := fun p => r p.val.1
  w := C.w+1+f.k+s.k
  valid := by
    intro p
    exact ⟨input_mono (C.valid _) (words_mono _ (by omega)),
      p.property.le.trans ((f.short _).trans (words_mono _ (by omega))),
      input_mono (s.safe _ _ p.property) (words_mono _ (by omega))⟩

def loopBody (b : Code (ℕ × X × ℕ × Y) Y) :
    Code (((ℕ × X) × ℕ × Y) × ℕ × Y) Y :=
  .seq (.gate (.pair (.fst (.fst L)) (.pair (.snd (.fst L)) R))) b

private theorem loop_cost (h r a m v b k : ℕ) (he : m*(v+1) ≤ bill h r k) :
    bill h r a+(8+m*(bill h v b+20))+1 ≤ bill h r (a+b+k+40) := by
  have hb := b_sum (le_refl (bill h v b)) (bill_lt h v 20).le
  have hm : m*(bill h v b+20) ≤ bill h r (k+(b+20+1)) := by
    apply le_trans (Nat.mul_le_mul_left _ hb)
    rw [bill,← mul_assoc]
    exact b_mul he le_rfl
  have hs := b_sum (b_sum (le_refl (bill h r a)) hm) (bill_lt h r 9).le
  exact le_trans (by omega) (hs.trans (bill_mono _ _ (by omega)))

def Eval.iter (f : Eval C n) (v : I → ℕ → Y) (s : StateOK C n v)
    (init : Eval C (fun i => v i 0)) (r : I → ℕ)
    (vol : Budget C (fun i => n i*(r i+1)))
    (step : Eval (f.rounds s r) (fun p => v p.val.1 (p.val.2+1))) :
    Eval C (fun i => v i (n i)) := by
  let p := f.both init
  let k := p.k+step.k+vol.k+40+C.w+1+f.k
  let code := Code.bind p.code (.loop (.fst R) (.snd R) (loopBody step.code))
  refine ⟨code,k,fun i => ?_⟩
  let t := bill (C.level i) (r i) step.k
  apply Runs.bind (y:=(n i,v i 0)) (a:=bill (C.level i) (C.vol i) p.k)
    (b:=8+n i*(t+20))
  · exact p.atCap (by unfold k;omega) _
  · apply Runs.loop (v i) (fun _ => t+17)
    · rfl
    · exact (f.short i).trans (words_mono _ (by unfold k;omega))
    · rfl
    · simp [Gate.safe]
    · simp [Gate.safe]
    · intro j hj
      apply Runs.seq (y:=(C.level i,C.data i,j,v i j)) (a:=16) (b:=t)
      · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
      · exact step.atCap (show step.k ≤ k by unfold k;omega) ⟨(i,j),hj⟩
      · omega
    · simp [Gate.size]
  · exact (loop_cost _ _ _ _ _ _ _ (vol.le i)).trans (bill_mono _ _ (by unfold k;omega))

def Eval.repeatAll (f : Eval C n) (v : I → ℕ → Y) (s : StateOK C n v)
    (init : Eval C (fun i => v i 0)) (len : Tiny C n)
    (step : Eval (f.rounds s C.vol) (fun p => v p.val.1 (p.val.2+1))) :
    Eval C (fun i => v i (n i)) :=
  f.iter v s init C.vol
    ⟨len.k,fun i => by rw [mul_comm]; exact Nat.mul_le_mul_left _ (len.bound i)⟩ step

def Eval.serial (f : Eval C n) (v : I → ℕ → Y) (s : StateOK C n v)
    (init : Eval C (fun i => v i 0)) (len : Budget C n)
    (step : Eval (f.rounds s (fun _ => 0)) (fun p => v p.val.1 (p.val.2+1))) :
    Eval C (fun i => v i (n i)) :=
  f.iter v s init (fun _ => 0) (len.down (by intro; simp)) step

end RealT4.Circuit
