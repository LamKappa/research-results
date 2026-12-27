import Candidate.Offline2087.Separate

namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota
variable {V : Type} [DecidableEq V]

def delta (vs : List V) (o : V) (r : V → Rat) (p : V) (z : Cap V) (e : Edge V) :=
  if e.1=p ∨ e.2=p then 0 else
  cheapest id (z (e.1,p)) (z (p,e.2)::costs vs o p e.1 e.2 z r)

def changeAt (u : Edge V) (q : Rat) (e : Edge V) := if u=e then q else 0
def patch (z : Cap V) (p : V) (e : Edge V) (q : Rat) : Cap V :=
  fun w => z w+changeAt e q w+changeAt (e.1,p) (-q) w+changeAt (p,e.2) (-q) w

def step (vs : List V) (o : V) (r : V → Rat) (p : V) (z : Cap V) (e : Edge V) :=
  patch z p e (delta vs o r p z e)

def straddles (S : Side V) (e : Edge V) (p : V) := (S e.1=S e.2 ∧ S e.1≠S p)
instance (S : Side V) (e : Edge V) (p : V) : Decidable (straddles S e p) :=
  inferInstanceAs (Decidable (S e.1=S e.2 ∧ S e.1≠S p))

variable {vs : List V} {o p : V} {r : V → Rat} {z : Cap V} {e : Edge V} {q : Rat}

structure Safe (vs : List V) (o : V) (r : V → Rat) (z : Cap V)
    (p : V) (e : Edge V) (q : Rat) : Prop where
  nn : 0 ≤ q
  endpoints : e.1=p ∨ e.2=p → q=0
  first : q ≤ z (e.1,p)
  second : q ≤ z (p,e.2)
  slack : ∀ S v, straddles S e p → S v≠S o → q ≤ cut vs z S-r v

theorem safe (h : Valid vs o z r) (p : V) (e : Edge V) :
    Safe vs o r z p e (delta vs o r p z e) := by
  unfold delta
  split
  · exact ⟨Rat.le_refl,fun _ => rfl,h.nn _,h.nn _,fun S v _ k => by
      have := h.demand S v k;grind⟩
  · next a =>
    let l := z (p,e.2)::costs vs o p e.1 e.2 z r
    let t := cheapest id (z (e.1,p)) l
    have k : ∀ u ∈ z (e.1,p)::l, t ≤ u := fun _ m => cheapest_le id _ _ m
    refine ⟨?_,fun v => False.elim (a v),k _ (.head _),k _ (.tail _ (.head _)),?_⟩
    · have s : t ∈ z (e.1,p)::l := cheapest_mem ..
      rcases List.mem_cons.mp s with m|m
      · change 0 ≤ t;rw [m];exact h.nn _
      rcases List.mem_cons.mp m with d|d
      · change 0 ≤ t;rw [d];exact h.nn _
      obtain ⟨S,v,_,b,w⟩ := exact_slack h d
      have z := h.demand _ _ b
      change 0 ≤ t;rw [w];grind
    · intro S v crossed diff
      have lo (T : Side V) (on : shore e.1 p e.2 T) (hits : T v≠T o) :
          t ≤ cut vs z T-r v := by
        obtain ⟨x,xm,y⟩ := cheapest_slack h on hits
        exact Rat.le_trans (k _ (.tail _ (.tail _ xm))) y
      unfold straddles at crossed
      by_cases u : S p=false
      · exact lo S (by unfold shore;grind) diff
      · rw [h.symmetric S]
        apply lo
        · unfold shore flip;grind
        · unfold flip;grind

theorem Safe.nn_after (m : Safe vs o r z p e q) (h : Valid vs o z r) (w : Edge V) :
    0 ≤ patch z p e q w := by
  have f := h.nn w;have n := m.nn;have k := m.first;have y := m.second
  have d := m.endpoints
  unfold patch changeAt
  by_cases x : (e.1,p)=(p,e.2)
  · have := d (.inl (Prod.mk.inj x).1);grind
  · by_cases g : (e.1,p)=w
    · rw [←g];grind
    · by_cases v : (p,e.2)=w
      · rw [←v];grind
      · grind

theorem pay_delta (h : Valid vs o z r) (w : Edge V → Rat) (p : V) (e : Edge V) (q : Rat) :
    pay (Network.complete vs) (patch z p e q) w =
      pay (Network.complete vs) z w+q*w e-q*w (e.1,p)-q*w (p,e.2) := by
  let l := Network.complete vs
  have id (u : Edge V) (b : Rat) :
      pay l (changeAt u b) w=b*w u := by
    apply Eq.trans _ (Payment.sum_one (simple_edges h.clean) (Stored.all_edges vs h.full u)
      (fun t => b*w t))
    apply sumOn_congr;intro i _
    unfold changeAt;split <;> grind
  have f (x y : Cap V) : pay l (fun u => x u+y u) w=pay l x w+pay l y w := by
    unfold pay;rw [←sumOn_add];exact sumOn_congr _ (fun i _ => Rat.add_mul ..)
  unfold patch
  change pay l _ _ = pay l _ _+_-_-_
  rw [f,f,f,id,id,id];grind

omit [DecidableEq V] in
theorem cut_price (z : Cap V) (S : Side V) (vs : List V) :
    cut vs z S = pay (Network.complete vs) z (fun e => Quota.bit (exits S e)) := by
  apply sumOn_congr;intro e _;unfold emit Quota.bit;split <;> grind

theorem cut_step (h : Valid vs o z r) (p : V) (e : Edge V) (q : Rat) (S : Side V) :
    cut vs (patch z p e q) S = cut vs z S - (if straddles S e p then q else 0) := by
  rw [cut_price,cut_price,pay_delta h]
  unfold straddles Quota.bit exits;dsimp only
  by_cases a : S e.1=true <;> by_cases b : S e.2=true <;> by_cases c : S p=true <;> simp [a,b,c] <;> grind

theorem Safe.preserve (u : Safe vs o r z p e q) (h : Valid vs o z r) :
    Valid vs o (patch z p e q) r := by
  refine ⟨h.full,h.clean,u.nn_after h,?_,?_⟩
  · intro S
    rw [cut_step h,cut_step h,h.symmetric S]
    unfold straddles flip;grind
  · intro S x v;rw [cut_step h]
    split
    · next t => have := u.slack _ _ t v;grind
    · have := h.demand S x v;grind

theorem Safe.cut_le (u : Safe vs o r z p e q) (h : Valid vs o z r) (S : Side V) :
    cut vs (patch z p e q) S ≤ cut vs z S := by
  rw [cut_step h];have := u.nn;split <;> grind

theorem Safe.unchosen (u : Safe vs o r z p e q) {x y : V} (m : (x,y)≠e) :
    patch z p e q (x,y) ≤ z (x,y) := by
  have := u.nn
  unfold patch changeAt;grind

end Offline2087.Split
