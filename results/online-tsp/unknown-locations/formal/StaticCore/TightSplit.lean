import StaticCore.SidePrices

namespace OnlineRTSP.Join
open Network
variable {V E : Type} {p : Instance V E} {l : List E} {x w : E → Rat}

def Tight (p : Instance V E) (l : List E) (x : E → Rat) (s : Mask V) :=
  rhs p s=true ∧ bill l (cross p s) x=1

theorem weighted_gain (p : Instance V E) (l : List E) (s : Mask V)
    (x w cost : E → Rat) (M : Rat) :
    weight (kept p l s) x (modified p s M cost w) =
      contributed p l s x w + 2*M*bill l (cross p s) x -
        bill l (cross p s) (fun i => x i*cost i) := by
  have pair (l : List E) (f g : E → Rat) : sumOn l f-sumOn l g=sumOn l (fun i => f i-g i) := by
    induction l with
    | nil => change (0:Rat)-0=0;grind
    | cons i l ih => change f i+sumOn l f-(g i+sumOn l g)=f i-g i+sumOn l _;grind
  rw [weight,kept,sum_mask,contributed]
  unfold bill
  rw [←sum_left,←sumOn_add,pair]
  apply sumOn_congr;intro i _
  simp only [chooseOn,touches,internal,modified,cross];grind

theorem carried {s : Mask V} {M : Rat} {cost : E → Rat}
    (h : Feasible p l x) (short : Shorter V l) (nd : l.Nodup)
    (nw : ∀ i ∈ l, 0 ≤ w i) (nm : 0 ≤ M)
    (both : BothSides p l s) (tight : Tight p l x s) (u : Estimates p l s w M cost) :
    bill l (cross p s) (fun i => x i*cost i) ≤ contributed p l s x w := by
  obtain ⟨j,_,neg⟩ := both.2
  have off : s (p.ends j).1=false := by
    unfold internal Join.neg at neg;grind
  have q (i) (m : i ∈ kept p l s) := modified_nonneg u nw nm m
  obtain ⟨f,res,bound⟩ := short _ (fewer p l s both)
    _ x (modified p s M cost w) (nd.filter _) (side_feasible p l s h (p.ends j).1)
    q
  have a := recover_side p l s off (f:=f)
  have low := modified_lower tight.1 u nw (a res)
  rw [weighted_gain, tight.2] at bound
  grind

theorem average_bridge [DecidableEq E] {s : Mask E} {C : Rat}
    (h : ∀ i ∈ l, 0 ≤ x i) (t : bill l s x=1)
    (q : bill l s (fun i => x i*w i) ≤ C) :
    ∃ i ∈ l, s i=true ∧ w i ≤ C := by
  classical
  rw [←sum_mask] at t q
  have pos : ∃ i ∈ l.filter s, 0 < x i := by
    apply Classical.byContradiction
    intro absent
    have eq := sumOn_congr (l.filter s) (f:=x) (g:=fun _ => 0)
      (fun i m => by
        have a := h i (List.mem_filter.mp m).1
        by_cases b : 0 < x i
        · exact False.elim (absent ⟨i,m,b⟩)
        · grind)
    rw [all_zero,t] at eq
    grind
  obtain ⟨j,m,n⟩ := pos
  apply Classical.byContradiction
  intro not
  have misses (i) (u : i ∈ l.filter s) : C < w i := by
    have v := List.mem_filter.mp u
    by_cases p : w i ≤ C
    · exact False.elim (not ⟨i,v.1,v.2,p⟩)
    · grind
  let g := l.filter s
  have sub (i) (m : i ∈ g) : x i*C ≤ x i*w i :=
    Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (misses i m)) (h i (List.mem_filter.mp m).1)
  have strict := Rat.mul_lt_mul_of_pos_left (misses j m) n
  rw [pop_sum m] at q
  have u := sum_scale g x C
  rw [pop_sum m (fun i => x i*C)] at u
  have low : sumOn (g.erase j) (fun i => x i*C) ≤ sumOn (g.erase j) (fun i => x i*w i) :=
    sumOn_mono _ (fun i e => sub i (in_previous e))
  unfold g at *
  grind

theorem tight_reduction [DecidableEq E] {s : Mask V} (h : Feasible p l x) (short : Shorter V l)
    (nd : l.Nodup) (nw : ∀ i ∈ l, 0 ≤ w i) (both : BothSides p l s) (tight : Tight p l x s) :
    Affordable p l w (weight l x w) := by
  let M := weight l x w + 1
  have positive : 0 ≤ M := by have := weight_nn h.nn nw;unfold M;grind
  obtain ⟨a,pa⟩ := prices_exist p s nw positive
  obtain ⟨b,pb⟩ := prices_exist p (neg s) nw positive
  have dual : Tight p l x (neg s) :=
    ⟨(even_complement h s).trans tight.1,by rw [flip_cut,tight.2]⟩
  have sa := carried h short nd nw positive both tight pa
  have sb := carried h short nd nw positive (reverse_both p l s both) dual pb
  rw [flip_cut] at sb
  have average : bill l (cross p s) (fun i => x i*(a i+b i+w i)) ≤ weight l x w := by
    rw [price_partition p l s x w]
    simp only [Rat.mul_add,bill_plus]
    grind
  obtain ⟨i,m,c,le⟩ := average_bridge (w:=fun i => a i+b i+w i) h.nn tight.2 average
  have ai := pa.nn i;have bi := pb.nn i;have wi := nw i m
  obtain ⟨u,solU,k,ca⟩ := pa.attained i (by unfold M;grind)
  obtain ⟨v,solV,j,cb⟩ := pb.attained i (by unfold M;grind)
  refine ⟨_,assembled solU solV k j,?_⟩
  rw [charges_combined nd m c k,ca,cb]
  exact le

end OnlineRTSP.Join
