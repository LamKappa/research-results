import Word3.DirectFlush
import Mathlib.Tactic.Linarith

/-! Completion of the finite fallback. Its cubic cost is absorbed
only under the size cutoff. It is never the fast branch. -/
namespace Word3.Direct
open Ram
variable {x : Instance} {n κ h w : ℕ} {m : Store}

theorem prep_run (hx : Admissible x n κ h) (hw : Wide κ h n w) (m : Store) :
    Achieves (box x n w) program m (prepTime x) fun z =>
      z 0 = ((4*x.c:ℕ):ℤ) ∧ z 1 = (start x:ℤ) ∧
        (∀ k, Select.row x k (four z (ptr x k))) := by
  obtain ⟨y,r,g⟩ := scan_run hx hw m
  let w' := Ram.set y 0 ((4*x.c:ℕ):ℤ)
  have i := assignRead (length_read hx hw y) 0 (by decide) (by decide)
  have j := assignRead (base_read hx hw w') 1 (by decide) (by decide)
  have T := r.seq (i.seq j)
  have ht : (passTime x + (resultSize.charge+17+(resultBase.charge+17)+1)+1) ≤ prepTime x := by
    simp [resultSize,resultBase,header,imm,times,plus,Term.charge,prepTime]
  apply (T.le ht).exec.imp
  intro z hz
  have same := hz 0 (.inl (by decide))
  have base := hz 1 (.inl (by decide))
  simp only [Ram.set,w',show ¬ (0:ℕ) = 1 by decide,↓reduceIte] at same base
  refine ⟨same,base,?_⟩
  intro k
  have hh (t : ℕ) (h : 64 ≤ t) : z t = y t := by
    rw [hz t (.inr (by unfold tmp;dsimp;omega))]
    simp [Ram.set,w',show t ≠ 1 by omega,show t ≠ 0 by omega]
  have hptr : 64 ≤ ptr x k := by unfold ptr start;omega
  have he : four z (ptr x k) = four y (ptr x k) := by
    unfold four
    rw [hh _ hptr,hh _ (by omega),hh _ (by omega),hh _ (by omega)]
  rw [he]
  exact g k

theorem run (hx : Admissible x n κ h) (hw : Wide κ h n w) (hm : Fits w m) :
    Achieves (box x n w) code m (steps x) x.Answers := by
  obtain ⟨y,t,r,ht,h0,h1,g⟩ := prep_run hx hw m
  have hy := r.safe hm
  let data : Store := fun i => y (start x + i)
  have ha : x.Answers data := by
    intro k
    have e := g k
    simpa only [Select.row,four,ptr,data,← Nat.add_assoc] using e
  have hs : Copy.Room (box x n w) (start x) (4*x.c) data := by
    have hc := hx.lengthC
    refine ⟨by unfold start;omega, by simp [box,device,directWords,start];omega,
      hw.control,fun i _ => hy _⟩
  obtain ⟨z,u,s,hu,hz⟩ := Copy.packs hs h0 h1 (fun _ _ => rfl) ha
  exact ⟨z,_,.seq r s,by unfold steps; omega,hz⟩

def directTime (n : ℕ) := (4*n+1) * (5000 + (n+1)*(100 + 1888*n)) + 4000

theorem time_bound (hx : Admissible x n κ h) : steps x ≤ directTime n := by
  have h1 := hx.lengthA
  have h2 := hx.lengthB
  have h3 := hx.lengthC
  simp only [steps,prepTime,passTime,oneTime,middleTime,innerTime,Temp.downTime,Term.charge,
    header,imm,directTime]
  have v := Nat.mul_le_mul (show x.a*x.b ≤ n*n from Nat.mul_le_mul h1 h2) h3
  have u := Nat.mul_le_mul h1 h3
  linarith only [h3,v,u,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

end Word3.Direct
