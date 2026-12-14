import RealT4.DotCompiler

namespace RealT4.Machine
variable {Y : Type} [Fmt Y] {M : ℕ}

def appendP : Code (List Y × List Y) (List Y) :=
  .seq (.gate (.pair (.lit 0) .arg))
    (foldrP (.gate (.cons (.fst R) (.snd R))))

theorem append_runs (xs ys : List Y) : Runs M appendP (xs,ys) (xs++ys) (40+25*xs.length) := by
  have he : ∀ y l, (y::l).Sublist xs → Runs M
      (.gate (.cons (.fst R) (.snd R))) (0,y,l++ys) ((y::l)++ys) 7 :=
    fun _ _ _ => .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
  have h := foldr_runs (0:ℕ) xs (fun l => l++ys) 7 he
  exact .seq (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 5)) h (by omega)

def joinP : Code (List (List Y)) (List Y) :=
  .seq (.bind revP (.gate (.pair (.lit 0) (.pair R .nil))))
    (.scan (.seq (.gate R) appendP))

theorem join_scan (xs : List (List Y)) (acc : List Y) :
    Runs M (.scan (.seq (.gate R) appendP)) (0,xs,acc) (xs.reverse.flatten++acc)
      (1+50*xs.length+25*xs.flatten.length) := by
  induction xs generalizing acc with
  | nil => exact .scanNil (by simp)
  | cons x xs ih =>
    rw [List.reverse_cons,List.flatten_append,List.flatten_singleton,List.append_assoc]
    refine Runs.scanCons (b:=43+25*x.length) ?_ (ih (x++acc)) ?_
    · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2)) (append_runs x acc) (by omega)
    · rw [List.length_cons,List.flatten_cons,List.length_append];omega

theorem join_runs (xs : List (List Y)) :
    Runs M joinP xs xs.flatten (35+70*(xs.length+xs.flatten.length)) := by
  have hr := join_scan (M:=M) xs.reverse []
  rw [List.append_nil,List.reverse_reverse,List.length_reverse,
    (List.reverse_perm xs).flatten.length_eq] at hr
  apply Runs.seq (y:=((0:ℕ),xs.reverse,[])) (a:=28+12*xs.length)
    (b:=1+50*xs.length+25*xs.flatten.length)
  · exact .bind (rev_runs xs) (.gate rfl (by simp [Gate.safe]) (by simp [Gate.size] : _ ≤ 14))
      (by omega)
  · exact hr
  · omega

end RealT4.Machine

namespace RealT4.Circuit
open RealT4.Machine
variable {I X Y : Type} [Fmt X] [Fmt Y] {C : Context I X}
  {xs ys : I → List Y}

def Eval.append (f : Eval C xs) (g : Eval C ys) (h : Budget C (fun i => (xs i).length)) :
    Eval C (fun i => xs i++ys i) :=
  (f.both g).chip appendP _
    (((Budget.const C 40).add (h.times (Budget.const C.unit 25))).down
      (b:=fun i => 40+25*(xs i).length) (fun i => by omega)) (Short.const C 0)
    (fun _ => append_runs _ _)

def Eval.flatten {xs : I → List (List Y)} (f : Eval C xs)
    (n : Budget C (fun i => (xs i).length))
    (m : Budget C (fun i => (xs i).flatten.length)) :
    Eval C (fun i => (xs i).flatten) :=
  f.chip joinP _
    (((Budget.const C 35).add ((n.add m).times (Budget.const C.unit 70))).down
      (b:=fun i => 35+70*((xs i).length+(xs i).flatten.length)) (fun i => by omega))
    (Short.const C 0) (fun _ => join_runs _)

end RealT4.Circuit
