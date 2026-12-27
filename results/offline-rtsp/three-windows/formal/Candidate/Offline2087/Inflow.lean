import Candidate.Offline2087.Leaf
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota Distribution
variable {V A : Type} [DecidableEq V] {B : Roots A V} {l m : Rows A V}
    {z : Cap V} {p u v o : V} {g : Graph V} {r : Side V} {vs : List V} {b : Rat}

theorem only_one (h : Branch r g) (x : (u,p) ∈ g) (y : (v,p) ∈ g) : u=v := by
  induction h with
  | empty => contradiction
  | @grow l e a _ k ih =>
    rcases List.mem_cons.mp x with d|d
    · rcases List.mem_cons.mp y with t|t
      · exact congrArg Prod.fst (d.trans t.symm)
      · subst e
        have := head_hit r t
        exact False.elim (by change reached r l p=false at k;change reached r l p=true at this;grind)
    · rcases List.mem_cons.mp y with t|t
      · subst e
        have := head_hit r d
        exact False.elim (by change reached r l p=false at k;change reached r l p=true at this;grind)
      · exact ih d t

theorem use_exact (h : Branch r g) (p : V) (full : ∀ v, v ∈ vs) (nd : vs.Nodup) :
    sumOn vs (fun u => if (u,p) ∈ g then (1:Rat) else 0) + Quota.bit (r p) =
      Quota.bit (reached r g p) := by
  by_cases k : ∃ u, (u,p) ∈ g
  · obtain ⟨u,m⟩ := k
    have q : sumOn vs (fun v => if (v,p) ∈ g then (1:Rat) else 0) = 1 := by
      apply Eq.trans _ (Payment.sum_one nd (full u) (fun _ => 1))
      apply sumOn_congr;intro v _
      by_cases x : (v,p) ∈ g
      · rw [only_one h x m,ite_eq_left m,ite_eq_left rfl]
      · have d : u≠v := fun e => x (e ▸ m)
        rw [ite_eq_right x,ite_eq_right d]
    have z : reached r g p=true ∧ r p=false := (h.ends m).2
    rw [q,z.2,z.1];decide +kernel
  · have q : sumOn vs (fun v => if (v,p) ∈ g then (1:Rat) else 0) = 0 := by
      apply Eq.trans _ (all_zero vs)
      exact sumOn_congr _ (fun v _ => ite_eq_right (fun m => k ⟨_,m⟩))
    have z : reached r g p=r p := by
      apply Bool.eq_iff_iff.mpr;rw [reach_iff]
      refine ⟨?_,Or.inl⟩
      rintro (m|⟨⟨u,v⟩,m,e⟩)
      · exact m
      · change v=p at e;subst v;exact False.elim (k ⟨u,m⟩)
    rw [q,z,Rat.zero_add]

def baseMass (B : Roots A V) (l : Rows A V) (p : V) :=
  Distribution.mass (old l) (fun a => B a p)

theorem incoming (h : RowsOK B z l) (p : V) (full : ∀ v, v ∈ vs) (nd : vs.Nodup) :
    sumOn vs (fun u => used l (u,p)) + baseMass B l p=covered B l p := by
  unfold used baseMass covered old
  rw [map_mass]
  unfold Distribution.mass
  rw [commute vs l (fun u w => if has (u,p) w.1 then w.2 else 0),←sumOn_add]
  apply sumOn_congr;intro w m
  have eq := use_exact (h.rooted w m) p full nd
  have a : sumOn vs (fun u => if has (u,p) w.1 then w.2 else 0) =
      w.2 * sumOn vs (fun u => if (u,p) ∈ w.1.2 then 1 else 0) := by
    rw [←sum_left];apply sumOn_congr;intro u _
    simp only [has,decide_eq_true_eq]
    split <;> grind
  have b (x : Bool) : (if x then w.2 else 0)=w.2*Quota.bit x := by
    unfold Quota.bit;split <;> grind
  dsimp only
  rw [a,b,b,←Rat.mul_add,eq];rfl

theorem singleton (p : V) (vs : List V) (full : ∀ v, v ∈ vs) (nd : vs.Nodup) (z : Cap V) :
    cut vs z (flip (Growth.single p))=sumOn vs (fun v => if v=p then 0 else z (v,p)) := by
  unfold cut Network.complete
  rw [sum_flat]
  apply sumOn_congr;intro v _
  rw [sum_map]
  by_cases a : v=p
  · rw [ite_eq_left a]
    apply Eq.trans _ (all_zero vs);apply sumOn_congr
    intro t _;simp [emit,exits,flip,Growth.single,a]
  · rw [ite_eq_right a]
    apply Eq.trans _ (Payment.sum_one nd (full p) (fun _ => z (v,p)))
    apply sumOn_congr;intro t _
    by_cases b : p=t
    · subst t;simp [emit,exits,flip,Growth.single,a]
    · simp [emit,exits,flip,Growth.single,a,b,Ne.symm b]

theorem covered_leaf (h : RowsOK B z l) {d : V → Rat} (a : Valid vs o z d)
    (q : p≠o) (need : b ≤ baseMass B l p+d p)
    (ready : ∀ u, u≠p → 0<z (u,p) → b ≤ covered B l u) :
    b ≤ covered B (leaves B b z p l vs) p := by
  let f := leaves B b z p l vs
  obtain ⟨ok,u,_⟩ := leaves_ok h p b vs
  by_cases k : b ≤ covered B f p
  · exact k
  have jump (x) (m : x ∈ vs) : (if x=p then 0 else z (x,p)) ≤ used f (x,p) := by
    split
    · exact mass_nn ok.norm.1 _
    · next n =>
      exact exhaust_in h p b vs ready (show covered B f p < b by grind) _ m n
  have mass := a.demand (flip (Growth.single p)) p (by simp [flip,Growth.single,Ne.symm q])
  rw [singleton _ _ a.full a.clean] at mass
  have coveredSum := Rat.le_trans mass (sumOn_mono vs jump)
  have price : sumOn vs (fun u => used f (u,p)) + baseMass B f p=covered B f p :=
    incoming ok p a.full a.clean
  have eq : baseMass B f p=baseMass B l p := u.prior _
  rw [eq] at price;grind

end Offline2087.Split
