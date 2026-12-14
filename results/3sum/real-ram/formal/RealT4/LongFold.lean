import RealT4.FinalRound

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine

variable {I X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z]
  {C : Context I X} {xs : I → List Y} {v : I → List Y → Z}

def Eval.longScans (f : Eval C xs) (s : AccOK C xs v) : Context (Scans xs) (X × Y × Z) :=
  (f.scans s).rebill (fun p => C.vol p.val.1)

private theorem fold_cost (h r a b m k : ℕ) (hl : m ≤ slow h k) :
    bill h r a + (32 + m*(bill h r b+13+18)) + 1 ≤ bill h r (a+k+b+72) := by
  have hb : bill h r b+13+18 ≤ bill h r (b+32) :=
    (show _ ≤ bill h r b + 31 by omega).trans
      (b_sum (le_refl _) (bill_lt h r 31).le)
  have hm := b_mul hb hl
  have hs := b_sum (b_sum (le_refl (bill h r a)) hm) (bill_lt h r 33).le
  rw [Nat.mul_comm _ m] at hs
  exact le_trans (by omega) (hs.trans (bill_mono _ _ (by omega)))

def Eval.foldAll (f : Eval C xs) (v : I → List Y → Z) (s : AccOK C xs v)
    (init : Eval C (fun i => v i []))
    (vol : Tiny C (fun i => (xs i).length))
    (step : Eval (f.longScans s) (fun p => v p.val.1 (p.val.2.1::p.val.2.2))) :
    Eval C (fun i => v i (xs i)) := by
  let p := f.both init
  let k := p.k+vol.k+step.k+72
  refine ⟨.bind p.code (foldrP (scanLayout step.code)),k,fun i => ?_⟩
  let t := bill (C.level i) (C.vol i) step.k
  apply Runs.bind (y:=(xs i,v i [])) (a:=bill (C.level i) (C.vol i) p.k)
    (b:=32+(xs i).length*(t+13+18))
  · exact p.atCap (by unfold k;omega) _
  · apply foldr_runs (C.entry i) _ (v i) (t+13)
    intro x l hl
    apply Runs.seq (y:=(C.level i,C.data i,x,v i l)) (a:=12) (b:=t)
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · exact step.atCap (show step.k ≤ k by unfold k;omega) ⟨(i,x,l),hl⟩
    · omega
  · exact fold_cost _ _ _ _ _ _ (vol.bound i)

def Eval.any {l : I → List Bool} (a : Eval C l) (b : Budget C (fun i => (l i).length)) :
    Eval C (fun i => (l i).any id) := by
  let v := fun (_ : I) (l : List Bool) => l.any id
  let s : AccOK C l v := ⟨0,fun _ _ _ => trivial⟩
  let d := a.scans s
  exact a.fold v s (C.bool false) b (d.use.right.left.or d.use.right.right)

end RealT4.Circuit
