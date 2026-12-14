import RealT4.Cuts

namespace RealT4

theorem total_prod {A B : Type} (a : List A) (b : List B) (f : A × B → ℤ) :
    total (a ×ˢ b) f = total a (fun x => total b (fun y => f (x,y))) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change total (b.map (Prod.mk x) ++ (xs ×ˢ b)) f = _
    rw [total_cons,← ih]
    simp [total,List.sum_append,Function.comp_def]

theorem total_flag {A : Type} (l : List A) (f : A → Bool) :
    total l (fun x => if f x then (1:ℤ) else 0) = (l.countP f:ℤ) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons,ih,List.countP_cons]
    cases he : f x <;> simp [add_comm]

theorem total_minus {A : Type} (l : List A) (f g : A → ℤ) :
    total l (fun x => f x-g x)=total l f-total l g := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [total_cons,ih];ring

namespace Machine
variable {A B : Type} [Fmt A] [Fmt B] {M : ℕ}

def pairsP : Code (List A × List B) (List (A × B)) :=
  .seq (.seq (.gate (.pair R L)) (mapP
    (.seq (.gate (.pair R L)) (mapP (.gate (.pair L R)))))) joinP

theorem pairs_runs (a : List A) (b : List B) :
    Runs M pairsP (a,b) (a ×ˢ b) (80+200*(a.length+a.length*b.length)) := by
  let p : Code (List B × A) (List (A × B)) :=
    .seq (.gate (.pair R L)) (mapP (.gate (.pair L R)))
  have each : ∀ x ∈ a, Runs M p (b,x) (b.map (Prod.mk x)) (26+b.length*(5+32)) := by
    intro x _
    exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 5))
      (map_runs (f:=Prod.mk x) b
        (fun _ _ => .gate rfl (by simp [Gate.safe]) (le_refl 5))) (by omega)
  have h := map_runs (f:=fun x => b.map (Prod.mk x)) a each
  let zs := a.map (fun x => b.map (Prod.mk x))
  have hj := join_runs (M:=M) zs
  have he : zs.flatten=a ×ˢ b := by
    change (a.map (fun x => b.map (Prod.mk x))).flatten =
      a.flatMap (fun x => b.map (Prod.mk x))
    rw [List.flatMap_def]
  rw [he,List.length_product,show zs.length=a.length from List.length_map _] at hj
  exact .seq (.seq (.gate rfl (by simp [Gate.safe]) (le_refl 5)) h le_rfl) hj (by nlinarith)

end Machine

noncomputable section
namespace Circuit
open RealT4.Machine
variable {I X A B : Type} [Fmt X] [Fmt A] [Fmt B] {C : Context I X}
  {a : I → List A} {b : I → List B}

def Eval.product (x : Eval C a) (y : Eval C b)
    (h : Budget C (fun i => (a i).length))
    (w : Budget C (fun i => (a i).length*(b i).length)) :
    Eval C (fun i => a i ×ˢ b i) :=
  (x.both y).chip pairsP _
    (((Budget.const C 80).add ((h.add w).times (Budget.const C.unit 200))).down
      (b:=fun i => 80+200*((a i).length+(a i).length*(b i).length)) (fun _ => by omega))
    (Short.const C 0) (fun _ => pairs_runs _ _)

end Circuit
end
end RealT4
