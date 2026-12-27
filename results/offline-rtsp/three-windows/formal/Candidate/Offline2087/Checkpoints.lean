import Candidate.Offline2087.Extension
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Distribution

abbrev NetworkState (V : Type) := (V → Rat) × Cap V
variable {V A : Type} [DecidableEq V]

def chargeOff (vs : List V) (o : V) (s : NetworkState V) (p : V) : NetworkState V :=
  let free := absentRate p s.1
  (free, eliminate vs o free p s.2)
def history (vs : List V) (o : V) (r : V → Rat) (z : Cap V) (l : List V) :=
  l.foldl (chargeOff vs o) (r,z)
def interim (vs : List V) (o : V) (r : V → Rat) (z : Cap V) (l : List V) (k : Nat) :=
  history vs o r z (l.take (l.length-k))
def stage (vs : List V) (o : V) (B : Roots A V) (base : Table A)
    (h r : V → Rat) (z : Cap V) (l : List V) (k : Nat) :=
  let s := interim vs o r z l k
  build vs o B base h s.1 s.2 (l.drop (l.length-k))

variable {vs l : List V} {o p : V} {B : Roots A V} {base : Table A}
    {h r : V → Rat} {z : Cap V} {D : Nat}

theorem rate_integral (t : ∀ x, IntegralAt D (r x)) (p v : V) :
    IntegralAt D (absentRate p r v) := by
  rw [absentRate];split
  · exact IntegralAt.zero _
  · exact t v

theorem forward (a : Valid vs o z r) (v : lattice D z) (w : ∀ x, IntegralAt D (r x))
    (l : List V) :
    let t := history vs o r z l
    Valid vs o t.2 t.1 ∧ lattice D t.2 ∧ (∀ x, IntegralAt D (t.1 x)) ∧
    (∀ x, t.1 x=r x ∨ t.1 x=0) ∧ total vs t.2 ≤ total vs z := by
  induction l generalizing r z with
  | nil => exact ⟨a,v,w,fun _ => .inl rfl,Rat.le_refl⟩
  | cons p l ih =>
    have j := free a p
    have g := rate_integral w p
    obtain ⟨f,m⟩ := scan_state j v g p (Network.complete vs)
    obtain ⟨k,k₁,k₂,t,e⟩ := ih (scan_ok j p (Network.complete vs)).1 f g
    refine ⟨k,k₁,k₂,?_,Rat.le_trans e m⟩
    intro x
    have z := t x
    rcases z with eq|eq
    · rw [absentRate] at eq;split at eq
      · exact .inr eq
      · exact .inl eq
    · exact .inr eq

theorem after (a : Request vs o B base h r z l) (u w : List V) (e : l=u++w) :
    let s := history vs o r z u
    Request vs o B base h s.1 s.2 w := by
  subst l
  induction u generalizing r z with
  | nil => exact a
  | cons p u ih => exact ih a.step

theorem partial_ok (a : Request vs o B base h r z l) (k : Nat) :
    let s := interim vs o r z l k
    Request vs o B base h s.1 s.2 (l.drop (l.length-k)) :=
  after a _ _ (List.take_append_drop ..).symm

theorem stage_start (vs : List V) (o : V) (B : Roots A V) (base : Table A)
    (h r : V → Rat) (z : Cap V) (l : List V) :
    stage vs o B base h r z l 0=seed base := by
  unfold stage;rw [Nat.sub_zero,List.drop_length];rfl

theorem stage_end (vs : List V) (o : V) (B : Roots A V) (base : Table A)
    (h r : V → Rat) (z : Cap V) (l : List V) :
    stage vs o B base h r z l l.length=build vs o B base h r z l := by
  unfold stage interim
  rw [Nat.sub_self,List.take_zero,List.drop_zero];rfl

theorem stage_succ (vs : List V) (o : V) (B : Roots A V) (base : Table A)
    (h r : V → Rat) (z : Cap V) (l : List V) {k : Nat} (m : k<l.length) :
    let p := l[l.length-(k+1)]'(by omega)
    let s := interim vs o r z l (k+1)
    stage vs o B base h r z l (k+1)=
      restore vs o B (absentRate p s.1) p s.2 (stage vs o B base h r z l k) (h p) :=
  by
    let n := l.length-(k+1)
    have pm : n<l.length := by unfold n;omega
    have t : l.length-k=n+1 := by unfold n;omega
    have u : l.drop n=l[n]::l.drop (n+1) := List.drop_eq_getElem_cons pm
    have v : l.take (n+1)=l.take n++[l[n]] := List.take_succ_eq_append_getElem pm
    unfold stage interim history
    dsimp only
    rw [t,u,v,List.foldl_append,List.foldl_cons,List.foldl_nil,build]
    rfl

theorem stage_small (a : Request vs o B base h r z l)
    (f : fine D base) (v : lattice D z) (w : ∀ x, IntegralAt D (r x))
    (cap : ∀ i, IntegralAt D (h i)) (k : Nat) :
    fine D (stage vs o B base h r z l k) := by
  have t := forward a.live v w (l.take (l.length-k))
  exact build_fine t.1 f t.2.1 t.2.2.1 cap _ _ (partial_ok a k).nonroot

end Offline2087.Split
