import RealT4.LoopCompiler

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine
variable {I X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z]
  {C : Context I X} {xs : I → List Y} {v : I → List Y → Z}

structure AccOK (C : Context I X) (xs : I → List Y) (v : I → List Y → Z) where
  k : ℕ
  safe : ∀ i l, l.Sublist (xs i) → InputOK (words (C.level i) k) (v i l)

abbrev Scans {I Y : Type} (xs : I → List Y) :=
  {p : I × Y × List Y // (p.2.1::p.2.2).Sublist (xs p.1)}

def Eval.scans (f : Eval C xs) (s : AccOK C xs v) : Context (Scans xs) (X × Y × Z) where
  data := fun p => (C.data p.val.1,p.val.2.1,v p.val.1 p.val.2.2)
  level := fun p => C.level p.val.1
  vol := fun _ => 0
  w := C.w+1+f.k+s.k
  valid := by
    intro p
    have ht : p.val.2.1 ∈ xs p.val.1 := p.property.subset (by simp)
    have hs := (ok_list _).mp (f.safe p.val.1) _ ht
    have hl : p.val.2.2.Sublist (xs p.val.1) := (List.sublist_cons_of_sublist _ (.refl _)).trans p.property
    exact ⟨input_mono (C.valid _) (words_mono _ (by omega)),
       input_mono hs (words_mono _ (by omega)),
       input_mono (s.safe _ _ hl) (words_mono _ (by omega))⟩

def scanLayout (b : Code (ℕ × X × Y × Z) Z) :
    Code ((ℕ × X) × Y × Z) Z := .seq (.gate (.pair (.fst L) (.pair (.snd L) R))) b

private theorem scan_cost (h r a b m k : ℕ) (hl : m ≤ bill h r k) :
    bill h r a + (32 + m*(bill h 0 b+13+18)) + 1 ≤ bill h r (a+k+b+72) := by
  have hb : bill h 0 b+13+18 ≤ slow h (b+32) := by
    have h' := s_sum (le_refl (slow h b)) (slow_lt h 31).le
    simp only [bill,zero_add,one_mul]
    omega
  have hm := b_mul hl hb
  have hs := b_sum (b_sum (le_refl (bill h r a)) hm) (bill_lt h r 33).le
  exact le_trans (by omega) (hs.trans (bill_mono _ _ (by omega)))

def Eval.fold (f : Eval C xs) (v : I → List Y → Z) (s : AccOK C xs v)
    (init : Eval C (fun i => v i []))
    (vol : Budget C (fun i => (xs i).length))
    (step : Eval (f.scans s) (fun p => v p.val.1 (p.val.2.1::p.val.2.2))) :
    Eval C (fun i => v i (xs i)) := by
  let p := f.both init
  let k := p.k+vol.k+step.k+72
  refine ⟨.bind p.code (foldrP (scanLayout step.code)),k,fun i => ?_⟩
  let t := bill (C.level i) 0 step.k
  apply Runs.bind (y:=(xs i,v i [])) (a:=bill (C.level i) (C.vol i) p.k)
    (b:=32+(xs i).length*(t+13+18))
  · exact p.atCap (by unfold k;omega) _
  · apply foldr_runs (C.entry i) _ (v i) (t+13)
    intro x l hl
    apply Runs.seq (y:=(C.level i,C.data i,x,v i l)) (a:=12) (b:=t)
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · exact step.atCap (show step.k ≤ k by unfold k;omega) ⟨(i,x,l),hl⟩
    · omega
  · exact scan_cost _ _ _ _ _ _ (vol.le i)

end RealT4.Circuit
