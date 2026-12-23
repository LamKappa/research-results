import Candidate.InitialPrice
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}


def Starts (r : List V) (f : V → Bool) := ∀ a ∈ r, f a=true
def Closed (g : Graph V) (f : V → Bool) := ∀ e ∈ g, f e.1=true → f e.2=true
def Found (g : Graph V) (roots : List V) (v : V) :=
  ∀ f, Starts roots f → Closed g f → f v=true
def Delivers (g : Graph V) (roots targets : List V) :=
  ∀ v ∈ targets, Found g roots v

theorem own (g : Graph V) (m : x ∈ roots) : Found g roots x := fun _ a _ => a _ m

theorem Found.more (a : Found g roots x) (incl : roots ⊆ late) (sub : g ⊆ h) :
    Found h late x := fun f y z => a f (fun _ m => y _ (incl m)) (fun _ m => z _ (sub m))

theorem Found.step (a : Found g roots x) (m : (x,y) ∈ g) : Found g roots y :=
  fun f t b => b _ m (a f t b)

theorem Found.via (a : Found g roots x) (other : Found g [x] y) : Found g roots y := by
  intro f c z
  exact other f (by intro v m;rw [List.mem_singleton.mp m];exact a f c z) z

theorem Delivers.covers (a : Delivers g roots targets) : Covers targets roots g :=
  fun f start flat x m => a x m f start (fun e v r => (flat e v).symm.trans r)

variable [DecidableEq V]

def beyond (roots : List V) (e : Edge V) :=
  decide (e.1 ∈ roots) && decide (e.2 ∉ roots)

def addOne (g : Graph V) (roots : List V) :=
  match g.find? (beyond roots) with
  | none => roots
  | some e => e.2::roots

def extend (g : Graph V) (r : List V) : Nat → List V
  | 0 => r
  | n+1 => addOne g (extend g r n)

def reach (vs : List V) (g : Graph V) (roots : List V) := extend g roots vs.length

theorem beyond_iff : beyond roots e=true ↔ e.1 ∈ roots ∧ e.2 ∉ roots := by simp [beyond]

theorem extend_more (g : Graph V) (r : List V) (n : Nat) : r ⊆ extend g r n := by
  induction n with
  | zero => exact fun _ m => m
  | succ n ih =>
    rw [extend,addOne];split
    · exact ih
    · exact fun _ m => .tail _ (ih m)

theorem extend_ok (g : Graph V) (r : List V) (n : Nat) : Delivers g r (extend g r n) := by
  induction n with
  | zero => exact fun _ m => own g m
  | succ n ih =>
    rw [extend,addOne]
    split
    · exact ih
    · rename_i e found
      have step := (beyond_iff.mp (List.find?_some found)).1
      intro v m;rcases List.mem_cons.mp m with eq|k
      · rw [eq];exact (ih _ step).step (List.mem_of_find?_eq_some found)
      · exact ih _ k

def gap (vs r : List V) := (vs.filter (fun x => decide (x ∉ r))).length

theorem add_progress (loc : Local vs g) (r : List V) :
    Closed g (fun v => decide (v ∈ r)) ∧ addOne g r=r ∨
      gap vs (addOne g r)<gap vs r := by
  rw [addOne];split
  · rename_i e;left;refine ⟨?_,rfl⟩
    intro i m q
    have z := List.find?_eq_none.mp e i m
    simp only [beyond,Bool.and_eq_true,decide_eq_true_eq] at z q ⊢;grind
  · rename_i z m;right
    have e := (loc z (List.mem_of_find?_eq_some m)).2
    have p := (beyond_iff.mp (List.find?_some m)).2
    apply Join.strict_progress _ _ _ e
    · simp [p]
    · simp
    · intro x _ q;simp at q;exact decide_eq_true q.2

theorem extend_closed (loc : Local vs g) (r : List V) (n : Nat) :
    Closed g (fun v => decide (v ∈ extend g r n)) ∨ gap vs (extend g r n)+n<gap vs r+1 := by
  induction n with
  | zero => right;simp [extend]
  | succ n ih =>
    rw [extend]
    rcases add_progress loc (extend g r n) with ⟨q,t⟩|lt
    · rw [t];exact .inl q
    · rcases ih with a|b
      · have eq : g.find? (beyond (extend g r n))=none := by
          apply List.find?_eq_none.mpr
          intro e m k
          have ⟨v,no⟩ := beyond_iff.mp k
          exact no (of_decide_eq_true (a e m (decide_eq_true v)))
        rw [addOne,eq];exact .inl a
      · right;omega

theorem reach_closed (loc : Local vs g) (r : List V) :
    Closed g (fun v => decide (v ∈ reach vs g r)) := by
  rcases extend_closed loc r vs.length with q|p
  · exact q
  have cap : gap vs r ≤ vs.length := List.length_filter_le ..
  have e : gap vs (extend g r vs.length)=0 := by omega
  rcases add_progress loc (extend g r vs.length) with ⟨a,_⟩|l
  · exact a
  · omega

theorem reach_iff (loc : Local vs g) : x ∈ reach vs g roots ↔ Found g roots x :=
  ⟨extend_ok g roots vs.length x,fun q =>
    of_decide_eq_true (q _ (fun _ m => decide_eq_true (extend_more g roots vs.length m))
      (reach_closed loc roots))⟩

end OnlineRTSP.Branch
