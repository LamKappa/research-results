import RealT4.Single

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine
variable {I X Y : Type} [Fmt X] [Fmt Y] {C : Context I X} {xs : I → List Y}

theorem filter_bound (h r a b m j : ℕ) (hl : m ≤ bill h r j) :
    bill h r a + (45 + m*(bill h 0 b+13+48)) + 1 ≤ bill h r (a+j+b+120) := by
  have hb : bill h 0 b+13+48 ≤ slow h (b+62) := by
    have h' := s_sum (le_refl (slow h b)) (slow_lt h 61).le
    simp only [bill,zero_add,one_mul]
    omega
  have hm := b_mul hl hb
  have hs := b_sum (b_sum (le_refl (bill h r a)) hm) (bill_lt h r 46).le
  exact le_trans (by omega) (hs.trans (bill_mono _ _ (by omega)))

def Eval.filter (f : Eval C xs) (h : Budget C (fun i => (xs i).length))
    (p : I → Y → Bool) (b : Eval f.items (fun j => p j.val.1 j.val.2)) :
    Eval C (fun i => (xs i).filter (p i)) := by
  let g := b.both f.items.use.right
  let k := f.k+h.k+g.k+120
  refine ⟨.bind f.code (selectP (adapt g.code)),k,fun i => ?_⟩
  let d := bill (C.level i) 0 g.k
  apply Runs.bind (y:=xs i) (a:=bill (C.level i) (C.vol i) f.k)
      (b:=45+(xs i).length*(d+13+48))
  · exact f.atCap (by unfold k;omega) _
  · have he : ∀ x ∈ xs i, ∃ y, Runs (words (C.level i) k) (adapt g.code) (C.entry i,x)
         (p i x,y) (d+13) ∧ (p i x=true → y=id x) := by
      intro x hx
      refine ⟨x,?_,fun _ => rfl⟩
      apply Runs.seq (y:=(C.level i,C.data i,x)) (a:=12) (b:=d)
      · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
      · exact g.atCap (show g.k≤k by unfold k;omega) ⟨(i,x),hx⟩
      · omega
    have ht := select_runs _ (p i) id he
    rw [List.map_id_fun] at ht
    exact ht
  · exact filter_bound _ _ _ _ _ _ (h.le i)

def Eval.literalList (C : Context I X) (a : ∀ x : Y, Eval C (fun _ => x)) :
    (l : List Y) → Eval C (fun _ => l)
  | [] => C.nil Y
  | x::xs => (a x).cons (Eval.literalList C a xs)

def Eval.toggle {a : I → ℝ} (f : Eval C a) : Eval C (fun i => -a i) :=
  ((f.minus f).minus f).change (fun _ => by simp)

end RealT4.Circuit
