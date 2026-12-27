import Candidate.Offline2087.Itinerary

/-! The two outer portions are disjoint in time.  Both are charged in
the same suffix. Only the pivot color could be used by both portions. -/
namespace Offline2087.Orbit
open OnlineRTSP OnlineRTSP.Network Quota
variable {C V : Type} [DecidableEq C] {c : Axis C}

def leftOf (c : Axis C) (x i : C) := decide (c.rank i≤c.rank x)
def rightOf (c : Axis C) (x i : C) := decide (c.rank x≤c.rank i)

theorem pivot (a : c.Good) (x : C) {l : List C} (clean : l.Nodup) :
    (l.filter (leftOf c x)).length+(l.filter (rightOf c x)).length =
      l.length+(if x∈l then 1 else 0) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp clean
    have t := ih v
    by_cases p : y=x
    · subst y
      simp only [u,ite_false] at t
      have b : leftOf c x x=true := decide_eq_true (Nat.le_refl _)
      have d : rightOf c x x=true := decide_eq_true (Nat.le_refl _)
      simp only [List.filter_cons,b,d,ite_true,List.length_cons,List.mem_cons_self]
      omega
    · have e : c.rank y≠c.rank x := fun h => p (a.distinct h)
      have m : x∈y::l ↔ x∈l := by simp [Ne.symm p]
      simp only [m]
      by_cases q : c.rank y<c.rank x
      · have b : leftOf c x y=true := decide_eq_true (by omega)
        have d : rightOf c x y=false := decide_eq_false (by omega)
        simp only [List.filter_cons,b,d,Bool.false_eq_true,ite_true,ite_false,List.length_cons]
        omega
      · have b : leftOf c x y=false := decide_eq_false (by omega)
        have d : rightOf c x y=true := decide_eq_true (by omega)
        simp only [List.filter_cons,b,d,Bool.false_eq_true,ite_true,ite_false,List.length_cons]
        omega

theorem slices {d : Space V} {D ρ : Rat} {l : List (VisitAt V)}
    (dia : Diameter d D) (pos : 0<ρ) (sorted : lined d ρ l)
    (root : C → V) (live : c.Good) (i : C)
    {a b : Rat} (nn : 0≤a) (interval : ∀ v ∈ l, a≤v.2 ∧ v.2≤b)
    (ok : C → Bool) (keep : ∀ v∈l, ok (c.place v.2)=true) :
    Paint.bill c d (rides c root l) i ≤
      ((c.labels.filter ok).length:Rat)*(2*D)+ρ*max 0 (b-max a (c.left i)) := by
  have nz (v) (m : v∈l) := Rat.le_trans nn (interval _ m).1
  let x := max a (c.left i)
  have same : max 0 (b-max a (c.left i))=max b x-x := by unfold x;grind
  rw [same]
  have ordered := List.Pairwise.filter ok live.sorted
  have limits (j) (_ : j∈c.labels.filter ok) (e : c.rank i≤c.rank j)
      (v) (m : v∈atColor c l j) : x≤v.2 ∧ v.2≤max b x := by
    obtain ⟨k,t⟩ := on_arc.mp m
    have u := live.start (nz v k) (i:=i) (by rw [t];exact e)
    have := interval _ k;unfold x;grind
  apply Rat.le_trans _ (toll dia pos sorted root live ordered nz (show x≤max b x by grind) limits)
  rw [Join.sum_mask]
  apply sumOn_mono
  intro j _
  unfold Paint.fee rides Join.chooseOn cost
  by_cases e : ok j=true
  · rw [ite_eq_left e]
    dsimp only
    split
    · split
      · exact Rat.le_refl
      · change (0:Rat) ≤ _
        exact nn_sum (l:=Network.moves (root j) (walk c l j++[root j])) (f:=fare d) (fun _ _ => d.pos ..)
    · exact Rat.le_refl
  · have z : atColor c l j=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v k
      obtain ⟨u,t⟩ := on_arc.mp k
      exact e (t ▸ keep _ u)
    rw [ite_eq_right e]
    split
    · split
      · change via d (root j) (root j) (walk c l j) ≤ 0
        rw [walk,z,List.map_nil,via_nil,d.diag];exact Rat.le_refl
      · exact Rat.le_refl
    · exact Rat.le_refl

theorem outer_slices {d : Space V} {D ρ : Rat} {l r : List (VisitAt V)}
    (dia : Diameter d D) (pos : 0<ρ) (first : lined d ρ l) (last : lined d ρ r)
    (root : C → V) (live : c.Good) (i : C)
    {b u v : Rat} (n : 0≤b) (t : b≤u)
    (f : ∀ x ∈ l, 0≤x.2 ∧ x.2≤b) (g : ∀ x ∈ r, u≤x.2 ∧ x.2≤v) :
    Paint.bill c d (rides c root l) i+Paint.bill c d (rides c root r) i ≤
      2*((c.labels.length:Rat)+1)*D+ρ*(max 0 (b-max 0 (c.left i))+max 0 (v-max u (c.left i))) := by
  have p := slices dia pos first root live i Rat.le_refl f (leftOf c (c.place b))
    (fun x m => decide_eq_true (live.advance (f x m).1 (f x m).2))
  have k := slices dia pos last root live i (Rat.le_trans n t) g (rightOf c (c.place b))
    (fun x m => decide_eq_true (live.advance n (Rat.le_trans t (g x m).1)))
  have a := pivot live (c.place b) live.clean
  rw [ite_eq_left (live.full _)] at a
  have eq := congrArg (fun j : Nat => (j:Rat)) a
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at eq
  have := congrArg (fun q => q*(2*D)) eq
  grind
end Offline2087.Orbit
