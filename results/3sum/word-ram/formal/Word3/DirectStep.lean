import Word3.DirectLogic
import Word3.DirectInput

namespace Word3.Direct
open Ram

variable {x : Instance} {n κ h w : ℕ} {m : Store} {k : Fin x.c} {i : Fin x.a} {j : Fin x.b}

def set4 (m : Store) (c v i j : ℤ) :=
  Ram.set (Ram.set (Ram.set (Ram.set m 5 c) 6 v) 7 i) 8 j

structure Acc (x : Instance) (s : Finset (Pair x)) (m : Store) : Prop where
  count : m 5 = ↑s.card
  weight : m 6 = score x s
  pos : (s = ∅ ∧ m 7 = 0 ∧ m 8 = 0) ∨
    ∃ p ∈ s, m 7 = (p.1.val:ℤ)+1 ∧ m 8 = (p.2.val:ℤ)+1

theorem clean {w : ℕ} (m : Store) :
    tmp.Realizes (box x n w) clear m (set4 m 0 0 0 0) 135 := by
  have step (m : Store) (i : ℕ) (hi : i < 12) :
      tmp.Realizes (box x n w) (tmp.assign i (imm 0)) m (Ram.set m i 0) 33 := by
    have g : Reads x n w m (imm 0) 0 := Reads.literal (v := 0) (by omega)
    exact tmp.assign_ok g.ok (by simp [tmp,Temp.span,imm,Term.height,box,device,directWords]; omega)
      (by simp [box,device,directWords];omega)
  exact (step m 5 (by decide)).seq ((step _ 6 (by decide)).seq
    ((step _ 7 (by decide)).seq (step _ 8 (by decide))))

theorem empty_acc (x : Instance) (m : Store) : Acc x ∅ (set4 m 0 0 0 0) := by
  refine ⟨?_,?_,Or.inl ⟨rfl,?_,?_⟩⟩ <;> simp [set4,Ram.set,score]

theorem Acc.same {s : Finset (Pair x)} (a : Acc x s m) {m' : Store}
    (g : ∀ i, 5 ≤ i → i ≤ 8 → m' i = m i) : Acc x s m' := by
  constructor
  · rw [g 5 (by decide) (by decide),a.count]
  · rw [g 6 (by decide) (by decide),a.weight]
  · rw [g 7 (by decide) (by decide),g 8 (by decide) (by decide)]
    exact a.pos

theorem Acc.push {s : Finset (Pair x)} (a : Acc x s m) (hf : (i,j) ∉ s) :
    Acc x (insert (i,j) s)
      (set4 m (m 5 + 1) (m 6 + x.f i*x.g j) (i.val+1) (j.val+1)) := by
  refine ⟨?_,?_,Or.inr ⟨(i,j),Finset.mem_insert_self _ _,?_,?_⟩⟩ <;>
    simp [set4,Ram.set,score,hf,a.count,a.weight,add_comm]

theorem assignRead {v : Term} {a : ℤ} (hv : Reads x n w m v a) (i : ℕ)
    (hi : i < 12) (ht : v.height ≤ 28) :
    tmp.Realizes (box x n w) (tmp.assign i v) m (Ram.set m i a) (v.charge+17) := by
  rw [← hv.val]
  exact tmp.assign_ok hv.ok (by simp [tmp,Temp.span,box,device,directWords];omega)
    (by simp [box,device,directWords];omega)

theorem push_run (hx : Admissible x n κ h) (hw : Wide κ h n w)
    (hi : m 3 = i.val) (hj : m 4 = j.val)
    {s : Finset (Pair x)} (ha : Acc x s m) (fresh : (i,j) ∉ s) :
    tmp.Realizes (box x n w) hit m
      (set4 m (m 5+1) (m 6+x.f i*x.g j) (i.val+1) (j.val+1)) 1200 := by
  have hctrl := hw.control
  have hwide := hctrl
  unfold directWords at hwide
  have hN := hx.lengthA
  have hB := hx.lengthB
  have hc := hw.counts
  have hsum := hw.sums
  have cs := count_le hx (insert (i,j) s)
  rw [Finset.card_insert_of_notMem fresh] at cs
  have vs := weight_le hx (insert (i,j) s)
  have v0 := weight_le hx s
  have eq : score x (insert (i,j) s) = x.f i*x.g j+score x s := by simp [score,fresh]
  rw [eq,add_comm] at vs
  have one (m' : Store) : Reads x n w m' (imm 1) 1 := Reads.literal (v := 1) (by omega)
  have r₁ := assignRead ((Reads.reg (by decide : 5 < 12) (rfl : m 5 = _)
    (by rw [ha.count]; omega)).add (one m) (by rw [ha.count]; omega)) 5 (by decide) (by decide)
  let m₁ := Ram.set m 5 (m 5 + 1)
  have hi' : m₁ 3 = i.val := by simp [m₁,Ram.set,hi]
  have hj' : m₁ 4 = j.val := by simp [m₁,Ram.set,hj]
  have f := Reads.pos (x:=x) (z:=x.f i) (by decide : 1 ≤ 4) (by decide : 3 < 12) hctrl
    (i.isLt.trans_le hN) hi' (by simpa using hx.tapef i) ((hx.weightsA i).trans hw.weights)
  have g := Reads.pos (by decide : 3 ≤ 4) (by decide : 4 < 12) hctrl
    (j.isLt.trans_le hB) hj' (hx.tapeg j) ((hx.weightsB _).trans hw.weights)
  have pr := f.scale g ((prod_le hx _ _).trans hw.products)
  have hreg : Reads x n w m₁ (.reg 6) (m 6) := Reads.reg (by decide)
    (by simp [m₁,Ram.set]) (by rw [ha.weight];omega)
  have r₂ := assignRead (hreg.add pr (by rw [ha.weight];omega)) 6 (by decide) (by decide)
  let m₂ := Ram.set m₁ 6 (m 6 + x.f i * x.g j)
  have r₃ := assignRead ((Reads.reg (by decide : 3 < 12)
    (by simp [m₂,Ram.set,hi'] : m₂ 3 = (i.val:ℤ)) (by omega)).add (one m₂) (by omega))
    7 (by decide) (by decide)
  let m₃ := Ram.set m₂ 7 ((i.val:ℤ)+1)
  have r₄ := assignRead ((Reads.reg (by decide : 4 < 12)
    (by simp [m₃,m₂,Ram.set,hj'] : m₃ 4 = (j.val:ℤ)) (by omega)).add (one m₃) (by omega))
    8 (by decide) (by decide)
  exact (r₁.seq (r₂.seq (r₃.seq r₄))).le (by decide)

theorem one_run (hx : Admissible x n κ h) (hw : Wide κ h n w)
    (hi : m 3 = i.val) (hj : m 4 = j.val) (hk : m 2 = k.val)
    (ha : Acc x (hits x k i.val (j.val+1)) m) :
    tmp.Ends (box x n w) check m 1800 fun z =>
      Acc x (hits x k i.val j.val) z ∧ Keep m z 5 9 := by
  have e := comparison hx hw hi hj hk
  have s : tmp.span (box x n w) diff.height := by
    have ht : diff.height ≤ 28 := by decide
    simp [tmp,Temp.span,box,device,directWords];omega
  rw [step k i j]
  split
  · rename_i hsum
    have ok := push_run hx hw hi hj ha (fresh k i j)
    have act := tmp.test_ok (b:=.skip) e.ok s (fun _ => ok)
      (fun h => (h (e.val.trans (sub_eq_zero.mpr hsum))).elim)
    apply (act.le (show diff.charge+1200+4 ≤ 1800 by decide)).ends
    refine ⟨ha.push (fresh k i j),?_⟩
    intro t ht
    simp [set4,Ram.set,show t ≠ 5 by omega,show t ≠ 6 by omega,
      show t ≠ 7 by omega,show t ≠ 8 by omega]
  · rename_i hne
    have act := tmp.test_ok (a:=hit) e.ok s
      (fun h => (hne (sub_eq_zero.mp (e.val.symm.trans h))).elim)
      (fun _ => Temp.Realizes.skip)
    exact (act.le (by decide)).ends ⟨ha,Keep.refl _ _ _⟩

end Word3.Direct
