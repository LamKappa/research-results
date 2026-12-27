import Candidate.Offline2087.Batch

/-! One sweep of all ordered pairs at p suffices. The proof is over
rational capacities and does not run a loop proportional to a denominator. -/
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota
variable {V : Type} [DecidableEq V]
    {vs : List V} {o p a b : V} {r : V → Rat} {z y : Cap V} {e : Edge V} {q : Rat}

theorem ends (z : Cap V) (q : Rat) (k : e.1≠p) (l : e.2≠p) :
    patch z p e q (e.1,p)=z (e.1,p)-q ∧
    patch z p e q (p,e.2)=z (p,e.2)-q ∧
    patch z p e q e=z e+q := by
  rcases e with ⟨a,b⟩
  change a≠p at k;change b≠p at l
  simp [patch,changeAt,k,l,Ne.symm k,Ne.symm l];grind

theorem incident (u : Safe vs o r z p e q) (v : V) :
    patch z p e q (v,p) ≤ z (v,p) ∧ patch z p e q (p,v) ≤ z (p,v) := by
  constructor
  · by_cases k : (v,p)=e
    · subst e;have t := u.endpoints (.inr rfl)
      unfold patch changeAt;rw [t];grind
    · exact u.unchosen k
  · by_cases k : (p,v)=e
    · subst e;have t := u.endpoints (.inl rfl)
      unfold patch changeAt;rw [t];grind
    · exact u.unchosen k

theorem blocked (h : Valid vs o z r) (p : V) (e : Edge V) :
    ¬eligible vs o r (step vs o r p z e) p e.1 e.2 := by
  rintro ⟨a,b,first,second,free⟩
  obtain ⟨m,n,_⟩ := ends z (delta vs o r p z e) a b
  unfold step at first second free
  rw [m] at first;rw [n] at second
  have c : delta vs o r p z e ∈ z (e.1,p)::z (p,e.2)::costs vs o p e.1 e.2 z r := by
    rw [delta,ite_eq_right (fun t => t.elim a b)];exact cheapest_mem ..
  rcases List.mem_cons.mp c with f|c
  · grind
  rcases List.mem_cons.mp c with f|c
  · grind
  obtain ⟨S,v,⟨l,k,d⟩,j,q⟩ := exact_slack h c
  apply free S ⟨l,k,d⟩
  refine ⟨v,j,?_⟩
  rw [cut_step h,ite_eq_left (show straddles S e p by unfold straddles;grind)]
  grind

theorem permanent (h : Valid vs o z r) (u : Safe vs o r z p e q)
    (k : eligible vs o r (patch z p e q) p a b) : eligible vs o r z p a b := by
  obtain ⟨ha,hb,pa,pb,c⟩ := k
  have i := (incident u a).1;have j := (incident u b).2
  refine ⟨ha,hb,by grind,by grind,?_⟩
  intro S t w
  obtain ⟨v,k,e⟩ := w
  apply c S t
  exact ⟨v,k,Rat.le_antisymm (Rat.le_trans (u.cut_le h S) (by rw [e];exact Rat.le_refl))
    ((u.preserve h).demand _ _ k)⟩

def scan (vs : List V) (o : V) (r : V → Rat) (p : V) (z : Cap V) (l : Graph V) :=
  l.foldl (step vs o r p) z
def eliminate (vs : List V) (o : V) (r : V → Rat) (p : V) (z : Cap V) :=
  scan vs o r p z (Network.complete vs)

structure Avoid (p : V) (z : Cap V) : Prop where
  incoming : ∀ v, v≠p → z (v,p)=0
  outgoing : ∀ v, v≠p → z (p,v)=0

theorem scan_ok (h : Valid vs o z r) (p : V) (l : Graph V) :
    Valid vs o (scan vs o r p z l) r ∧ ∀ a b,
      eligible vs o r (scan vs o r p z l) p a b →
      eligible vs o r z p a b ∧ (a,b) ∉ l := by
  induction l generalizing z with
  | nil => exact ⟨h,fun _ _ k => ⟨k,by simp⟩⟩
  | cons e l ih =>
    have u := safe h p e
    obtain ⟨t,v⟩ := ih (u.preserve h)
    refine ⟨t,fun a b hit => ?_⟩
    obtain ⟨k,r⟩ := v _ _ hit
    refine ⟨permanent h u k,fun m => ?_⟩
    rcases List.mem_cons.mp m with eq|m
    · subst e;exact blocked h p _ k
    · exact r m

theorem eliminated (h : Valid vs o z r) (n : p≠o) (free : r p=0) :
    Valid vs o (eliminate vs o r p z) r ∧ Avoid p (eliminate vs o r p z) := by
  obtain ⟨v,k⟩ := scan_ok h p (Network.complete vs)
  let u := eliminate vs o r p z
  have ok : Valid vs o u r := v
  have off (i) (t : i≠p) : u (i,p)=0 := by
    by_cases e : 0<u (i,p)
    · obtain ⟨a,f⟩ := available ok n free t e
      exact False.elim ((k _ _ f).2 (in_complete.mpr ⟨h.full _,h.full _⟩))
    · have := ok.nn (i,p);grind
  refine ⟨v,off,fun i m => ?_⟩
  have a : cut vs u (flip (Growth.single p))=0 := by
    apply Eq.trans _ (all_zero (Network.complete vs))
    apply sumOn_congr; rintro ⟨x,y⟩ _
    unfold emit;split
    · next l =>
      have d : x≠p ∧ y=p := by unfold exits flip Growth.single at l;grind
      rw [d.2,off x d.1]
    · rfl
  rw [←ok.symmetric] at a
  have b := arc_le ok.nn ok.full (S:=Growth.single p) (a:=p) (b:=i)
    (decide_eq_true rfl) (decide_eq_false m)
  change u (p,i)=0
  exact Rat.le_antisymm (Rat.le_trans b (by rw [a];exact Rat.le_refl)) (ok.nn _)

theorem keep_absent (u : Safe vs o r z p e q) {x : V} (n : x≠p) (d : Avoid x z) :
    Avoid x (patch z p e q) := by
  have f (v w) (t : v=x ∨ w=x) (k : v≠w) : patch z p e q (v,w)=0 := by
    have x₀ : z (v,w)=0 := by
      rcases t with a|a
      · subst v;exact d.outgoing w (Ne.symm k)
      · subst w;exact d.incoming v k
    have key : e=(v,w) → q=0 := by
      intro b;subst e
      have a := u.first;have b := u.second;have c := u.nn
      rcases t with t|t
      · subst v;have := d.outgoing p (Ne.symm n);grind
      · subst w;have := d.incoming p (Ne.symm n);grind
    have w₁ : (e.1,p)=(v,w) → q=0 := by
      intro h;have f := u.first;have := u.nn;rw [h,x₀] at f;grind
    have w₂ : (p,e.2)=(v,w) → q=0 := by
      intro h;have f := u.second;have := u.nn;rw [h,x₀] at f;grind
    unfold patch changeAt;grind
  exact ⟨fun v m => f v x (.inr rfl) m,fun v m => f x v (.inl rfl) (Ne.symm m)⟩

theorem preserved (h : Valid vs o z r) {x : V} (k : x≠p) (d : Avoid x z) :
    Avoid x (eliminate vs o r p z) := by
  unfold eliminate scan
  generalize Network.complete vs=l
  induction l generalizing z with
  | nil => exact d
  | cons e l ih =>
    have v := safe h p e
    exact ih (v.preserve h) (keep_absent v k d)
end Offline2087.Split
