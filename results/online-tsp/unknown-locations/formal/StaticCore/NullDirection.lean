import StaticCore.TriangleCut
namespace OnlineRTSP.Join
open Network

variable {V E : Type} [DecidableEq V] {p : Instance V E} {l : List E} {x : E → Rat}
    {vs : List V}

theorem full_degree {e : E} (nd : vs.Nodup) (loc : Within vs (p.ends e))
    (d : (p.ends e).1 ≠ (p.ends e).2) : loadNames p vs e=2 := by
  have unit (v : V) (m : v ∈ vs) : sumOn vs (fun t => if v=t then 1 else 0)=1 := by
    rw [sum_perm (List.perm_cons_erase m)]
    change (if v=v then (1:Rat) else 0)+sumOn (vs.erase v) _=_
    have zero : sumOn (vs.erase v) (fun t => if v=t then (1:Rat) else 0)=0 := by
      refine Eq.trans ?_ (all_zero (vs.erase v))
      exact sumOn_congr _ (fun i k => ite_eq_right (Ne.symm (gone nd m i k)))
    rw [zero,ite_eq_left rfl,Rat.add_zero]
  have eq (t) : incidentRow p t e =
      (if (p.ends e).1=t then 1 else 0)+(if (p.ends e).2=t then 1 else 0) := by
    unfold incidentRow atVertex cross point;grind
  rw [loadNames,sumOn_congr _ (fun i _ => eq i),sumOn_add,unit _ loc.1,unit _ loc.2];grind

theorem row_total (nd : vs.Nodup) (loc : ∀ i ∈ l, Within vs (p.ends i))
    (nl : ∀ i ∈ l, (p.ends i).1≠(p.ends i).2) (h : E → Rat) :
    sumOn vs (fun i => weight l h (incidentRow p i)) = sumOn l h*2 := by
  unfold weight
  rw [commute,←sum_scale]
  apply sumOn_congr;intro e m
  rw [sum_left,←full_degree nd (loc e m) (nl e m)]
  rfl

theorem redundant {a b u : V} (ma : a ∈ vs) (mb : b ∈ vs) (mu : u ∈ vs)
    (au : a ≠ u) (bu : b ≠ u) (nd : vs.Nodup)
    (loc : ∀ i ∈ l, Within vs (p.ends i))
    (nl : ∀ i ∈ l, (p.ends i).1≠(p.ends i).2)
    (full : ∀ i ∈ l, incidentRow p a i + incidentRow p b i=1)
    {h : E → Rat} (zero : ∀ i ∈ vs.erase u, weight l h (incidentRow p i)=0) :
    ∀ i ∈ vs, weight l h (incidentRow p i)=0 := by
  have occ (i : V) (m : i ∈ vs) (ne : i≠u) : i ∈ vs.erase u :=
    (List.mem_cons.mp ((List.perm_cons_erase mu).mem_iff.mp m)).resolve_left ne
  have z : sumOn l h=0 := by
    have q : sumOn l h=weight l h (incidentRow p a)+weight l h (incidentRow p b) := by
      unfold weight;rw [←sumOn_add]
      apply sumOn_congr;intro e me
      rw [←Rat.mul_add,full e me,Rat.mul_one]
    rw [q,zero a (occ a ma au),zero b (occ b mb bu),Rat.zero_add]
  have total := row_total nd loc nl h
  rw [z,Rat.zero_mul,pop_sum mu] at total
  have t := sumOn_congr (vs.erase u) (g:=fun _ => 0) zero
  rw [t,all_zero,Rat.add_zero] at total
  intro i m
  by_cases e : i=u
  · rw [e];exact total
  · exact zero i (occ i m e)

variable [DecidableEq E]

theorem parallel_free {a b : E} (d : a≠b) (x : a ∈ l) (y : b ∈ l) (nd : l.Nodup)
    (same : ∀ i ∈ vs, incidentRow p i a=incidentRow p i b) :
    ∃ h, kernelVector l vs (incidentRow p) h := by
  have mb := (List.mem_cons.mp ((List.perm_cons_erase x).mem_iff.mp y)).resolve_left d.symm
  let h := fillEntry a 1 (fillEntry b (-1) (fun _ : E => 0))
  refine ⟨h,⟨a,x,by simp [h,fillEntry]⟩,?_⟩
  intro i mi
  have zero : weight ((l.erase a).erase b) (fun _ => 0) (incidentRow p i)=0 := by
    simp only [weight,Rat.zero_mul,all_zero]
  unfold h
  rw [pop_filled nd x,pop_filled (nd.erase _) mb,zero,same i mi]
  grind

theorem escaped {vs : List V} (nd : vs.Nodup) (list : l.Nodup) (nonempty : l≠[])
    (pos : ∀ i ∈ l, 0 < x i) (ok : Feasible p l x)
    (nl : ∀ i ∈ l, (p.ends i).1≠(p.ends i).2)
    (size : l.length=vs.length)
    (touch : ∀ i ∈ l, Within vs (p.ends i))
    (degree2 : ∀ a ∈ vs, degree p l a=2)
    (tight : ∀ a ∈ vs, Tight p l x (point a))
    (no : ∀ s, Tight p l x s → ¬BothSides p l s) :
    ∃ h, kernelVector l vs (incidentRow p) h := by
  have use : ∃ u, u ∈ vs := by
    cases e : vs with
    | cons u l => exact ⟨u,.head _⟩
    | nil => rw [e,List.length_nil] at size;exact False.elim (nonempty (List.length_eq_zero_iff.mp size))
  obtain ⟨u,mu⟩ := use
  obtain ⟨a,b,q⟩ := incident_pair (degree2 u mu)
  have fresh : a≠b := by
    have m := list.filter (atVertex p u)
    rw [q] at m;simpa using m
  have ma : a ∈ l ∧ atVertex p u a=true :=
    List.mem_filter.mp (by rw [q];exact .head _)
  have mb : b ∈ l ∧ atVertex p u b=true :=
    List.mem_filter.mp (by rw [q];exact .tail _ (.head _))
  obtain ⟨i,iu,fi⟩ := true_incident ma.2
  obtain ⟨j,ju,fj⟩ := true_incident mb.2
  have hi : i ∈ vs := by
    have ⟨c,d⟩ := touch a ma.1;unfold endsAt at fi;grind
  have hj : j ∈ vs := by
    have ⟨c,d⟩ := touch b mb.1;unfold endsAt at fj;grind
  by_cases ij : i=j
  · subst j
    apply parallel_free fresh ma.1 mb.1 list
    intro z _
    unfold endsAt at fi fj
    unfold incidentRow atVertex cross point
    grind
  have fan : Faces p l u i j := by
    intro v m e
    have choice : v ∈ [a,b] := by rw [←q];exact List.mem_filter.mpr ⟨m,e⟩
    unfold endsAt at fi fj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
    unfold atVertex cross point
    grind
  have cover := bipartite iu ju ij ma.1 fi nl fan pos ok (tight _ mu) (tight _ hi) (tight _ hj) no
  obtain ⟨h,n,zero⟩ := room_kernel list (show (vs.erase u).length < l.length by
    rw [size];exact without mu) (incidentRow p)
  exact ⟨h,n,redundant hi hj mu iu ju nd touch nl cover zero⟩

theorem kernel_at_vertices (list : l.Nodup) (alive : l≠[]) (ok : Feasible p l x)
    (pos : ∀ i ∈ l, 0 < x i) (small : ∀ e ∈ l, x e < 1)
    (nl : ∀ i ∈ l, (p.ends i).1≠(p.ends i).2)
    (no : ∀ s, Tight p l x s → ¬BothSides p l s) (vs : List V) (nd : vs.Nodup) :
    ∃ h, kernelVector l (binding p l x vs) (incidentRow p) h := by
  let b := binding p l x vs
  have tight (v) (m : v ∈ b) := (in_binding.mp m).2
  have clean : b.Nodup := nd.filter _
  by_cases n : b.length < l.length
  · exact room_kernel list n _
  have ⟨sz,d,t⟩ := balance_rows (p:=p) (l:=l) clean
    (fun _ m => twice_touched small (tight _ m)) (Nat.le_of_not_gt n)
  exact escaped clean list alive pos ok nl sz t d tight no

end OnlineRTSP.Join
