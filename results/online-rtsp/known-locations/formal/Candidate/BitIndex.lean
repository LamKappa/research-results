import Candidate.BitFamilyMap
namespace OnlineRTSP.Bit
open Stack
variable {I A B : Type} {n : I → Nat} {s : I → Expr} {len : I → Nat}

def incRange (l : List Nat) := l++[l.length]

theorem countUp (k : Nat) : repeatN incRange [] k=List.range k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatN,ih,incRange,List.length_range,List.range_succ]

theorem width_range (k : Nat) : width (List.range k) ≤ (4*k+6)*k+1 := by
  have e : ∀ a ∈ List.range k, width a ≤ 4*k+5 := by
    intro a h
    have := List.mem_range.mp h
    have r := (width_nat a).2;unfold digits at r
    have := Nat.log2_le_self a;omega
  have b := width_list e
  rw [List.length_range] at b
  exact b

theorem Unary.range (h : Unary n s len) : Ready n s (fun i => List.range (len i)) := by
  have m := ((((Bounded.const _ 4).times h.bound).plus (Bounded.const _ 6)).times h.bound).plus
    (Bounded.const _ 1)
  have r := h.asList.repeatN (h.asList.nil Nat) (fun _ => incRange) m
    (fun i k e => by
      rw [List.length_replicate] at e
      rw [countUp];exact Nat.le_trans (width_range k)
        (Nat.add_le_add (Nat.mul_le_mul (by omega) e) (Nat.le_refl _)))
    (fun _ _ t _ => t.append (t.length.cons (t.nil Nat)))
  exact r.same (fun i => by rw [List.length_replicate,countUp])

theorem finRange_vals (k : Nat) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem (by simp)
  intro i e q
  rw [List.getElem_map,List.getElem_finRange,List.getElem_range];rfl

theorem Unary.indices (h : Unary n s len) :
    Display n s (fun i => List.finRange (len i)) (fun _ => Fin.val) :=
  h.range.same (a':=fun i => (List.finRange (len i)).map Fin.val) (fun _ => (finRange_vals _).symm)

theorem Unary.sites (h : Unary n s len) :
    Display n s (fun i => OnlineRTSP.sites (len i)) (fun _ => tagSite) := by
  have u := h.indices.transform (fun _ a => a.val+1) (fun t _ => t.add (t.const 1))
  apply ((h.range.const 0).cons u.values).same
  intro i
  simp only [OnlineRTSP.sites,List.map_cons,List.map_map];rfl

theorem fin_loc {m : Nat} (i : Fin m) : (List.finRange m)[i.val]?=some i := by
  rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange];rfl

theorem site_loc {m : Nat} (x : Site m) : (sites m)[tagSite x]?=some x := by
  cases x with
  | none => rfl
  | some i => rw [sites,tagSite,List.getElem?_cons_succ,List.getElem?_map,fin_loc];rfl

theorem rectangular (l : List A) (f : A → List B) {c : Nat}
    (len : ∀ x, (f x).length=c) {i j : Nat} {x : A} {y : B}
    (hx : l[i]?=some x) (hy : (f x)[j]?=some y) : (l.flatMap f)[i*c+j]?=some y := by
  induction l generalizing i with
  | nil => simp at hx
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hx;subst a
      rw [Nat.zero_mul,Nat.zero_add,List.flatMap_cons,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).1,hy]
    | succ i =>
      rw [List.getElem?_cons_succ] at hx
      rw [List.flatMap_cons,Nat.succ_mul,List.getElem?_append_right (by rw [len];omega),len,
        show i*c+c+j-c=i*c+j by omega]
      exact ih hx

theorem flat_loc {m : Nat} (d : Data m) (x y : Site m) :
    (distances d)[tagSite x*(m+1)+tagSite y]?=some (d.dist x y) := by
  apply rectangular (sites m) (fun a => (sites m).map (d.dist a))
    (by intro a;simp [sites]) (site_loc x)
  rw [List.getElem?_map,site_loc];rfl

theorem Ready.index [Codec A] {l : I → List A} {a : I → Nat} (h : Ready n s l)
    (t : Ready n s a) : Ready n s (fun i => (l i)[a i]?) :=
  (h.drop t).headOpt.same (fun _ => List.head?_drop)

theorem Ready.indexOf [Codec A] {l : I → List A} {a : I → Nat} {x z : I → A}
    (h : Ready n s l) (t : Ready n s a) (base : Ready n s z)
    (hit : ∀ i, (l i)[a i]?=Option.some (x i)) : Ready n s x :=
  ((h.index t).fromOpt base).same (fun i => by rw [hit];rfl)

end OnlineRTSP.Bit
