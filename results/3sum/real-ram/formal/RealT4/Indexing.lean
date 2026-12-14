import RealT4.Iter
import RealT4.Scatter

namespace RealT4.Machine

def rangeP : Code ℕ (List ℕ) :=
  .seq (.loop .arg .nil (.gate (.cons (.fst R) (.snd R)))) revP

theorem range_runs {M n : ℕ} (hn : n ≤ M) :
    Runs M rangeP n (List.range n) (15+22*n) := by
  apply Runs.seq (y:=(List.range n).reverse) (a:=5+n*10) (b:=8+n*12)
  · apply Runs.loop (fun i => (List.range i).reverse) (fun _ => 7)
    · rfl
    · exact hn
    · rfl
    · trivial
    · trivial
    · intro i _
      exact .gate (by simp [Gate.val,List.range_succ]) (by simp [Gate.safe]) (by decide)
    · simp [Gate.size]
  · simpa using (rev_runs (M:=M) (List.range n).reverse)
  · omega

variable {Y : Type} [Fmt Y]

abbrev IndexState (Y : Type) := ℕ × Tree Y

def addIndex : Code (ℕ × Y × IndexState Y) (IndexState Y) :=
  .bind (.seq (.gate (.pair (.pair L (.snd R)) (.fst R))) Tree.writeP)
    (.gate (.pair (.nat .add (.fst (.snd (.snd L))) (.lit 1)) R))

def indexP : Code (ℕ × List Y) (Tree Y) :=
  .seq (.seq (.gate (.pair L (.pair R (.pair (.lit 0) .empty)))) (.scan addIndex)) (.gate R)

def material (h : ℕ) (xs : List Y) (j : ℕ) (t : Tree Y) : Tree Y :=
  match xs with
  | [] => t
  | y::ys => material h ys (j+1) (Tree.write h j y t)

def indexed (h : ℕ) (xs : List Y) := material h xs 0 .empty

variable {M h : ℕ}
theorem index_scan (c : Spec M h) (xs : List Y) (j : ℕ) (t : Tree Y) (hx : j+xs.length ≤ M) :
    Runs M (.scan addIndex) (h,xs,j,t) (j+xs.length,material h xs j t)
      (1+xs.length*(85+h*160)) := by
  induction xs generalizing j t with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, material]
    exact .scanNil (by simp)
  | cons y ys ih =>
    rw [List.length_cons] at hx
    rw [List.length_cons,material,show j+(ys.length+1)=j+1+ys.length by omega]
    let v := Tree.write h j y t
    refine Runs.scanCons (z:=(j+1,v)) (b:=80+h*160) ?_
      (ih (j+1) v (by omega)) ?_
    · apply Runs.bind (y:=v) (a:=65+h*160) (b:=12)
      · apply Runs.seq (y:=((h,j,t),y)) (a:=14) (b:=50+h*160)
        · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
        · exact Tree.writeP_runs t y c.two c.depth (by omega)
        · omega
      · refine .gate rfl ?_ (by simp [Gate.size])
        simp only [Gate.safe,Gate.val,Arith.act,true_and,and_true]
        exact ⟨by omega,show j+1 ≤ M by omega⟩
      · omega
    · rw [Nat.succ_mul]; omega

theorem index_runs (c : Spec M h) (xs : List Y) (hx : xs.length ≤ M) :
    Runs M indexP (h,xs) (indexed h xs) (16+xs.length*(85+h*160)) := by
  have hs := index_scan c xs 0 .empty (by simpa)
  apply Runs.seq (y:=(0+xs.length,indexed h xs)) (a:=12+xs.length*(85+h*160)) (b:=2)
  · exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 10))
      hs (by omega)
  · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
  · omega

omit [Fmt Y] in
theorem material_before (xs : List Y) (j i h : ℕ) (t : Tree Y) (d : Y)
    (hb : i < j) (hk : j+xs.length ≤ 2^h) :
    Tree.fetch h i (material h xs j t) d = Tree.fetch h i t d := by
  induction xs generalizing j t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at hk
    rw [material, ih (j+1) _ (by omega) (by omega),
        Tree.fetch_write (by omega) (by omega), ite_eq_right hb.ne]

omit [Fmt Y] in
theorem material_at (xs : List Y) (j h : ℕ) (t : Tree Y) (d : Y)
    (hk : j+xs.length ≤ 2^h) {i : ℕ} (hi : i < xs.length) :
    Tree.fetch h (j+i) (material h xs j t) d = xs[i] := by
  induction xs generalizing i j t with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.length_cons] at hk hi
    rw [material]
    cases i with
    | zero =>
      rw [Nat.add_zero,material_before xs _ _ _ _ d (by omega) (by omega),
          Tree.fetch_write (by omega) (by omega),ite_eq_left rfl]
      rfl
    | succ i =>
      rw [show j + i.succ = (j+1)+i by omega]
      exact ih (j+1) _ (by omega) (by omega)

omit [Fmt Y] in
theorem indexed_at (xs : List Y) (d : Y) (hx : xs.length ≤ 2^h)
    {i : ℕ} (hi : i < xs.length) :
    Tree.fetch h i (indexed h xs) d = xs[i] := by
  simpa [indexed] using (material_at xs 0 h .empty d (by simpa) hi)

end RealT4.Machine
