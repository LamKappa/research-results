import StaticCore.IntegralJoin
namespace OnlineRTSP.Network

variable {V : Type}
def incidence (g : Graph V) := g.flatMap fun e => [e.1,e.2]

def repairing (g : Graph V) (a b : V) : Join.Instance V (Edge V) :=
  ⟨id,incidence g ++ [a,b]⟩

def flips (c : V → Bool) (g : Graph V) :=
  Join.toggle g (fun e => c e.1 ^^ c e.2)

theorem parity_of_incidence (c : V → Bool) (g : Graph V) :
    Join.toggle (incidence g) c=flips c g := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    change Join.toggle ([e.1,e.2]++incidence g) c=_
    rw [Join.toggle_join,ih]
    change (_ ^^ flips c g)=((c e.1 ^^ c e.2) ^^ flips c g)
    rw [Join.toggle_cons,Join.toggle_cons,Join.empty_toggle];simp

theorem odd_side (c : V → Bool) (g : Graph V) (a b : V) :
    Join.rhs (repairing g a b) c = (flips c g ^^ (c a ^^ c b)) := by
  change Join.toggle (incidence g ++ [a,b]) c=_
  rw [Join.toggle_join,parity_of_incidence,Join.toggle_cons,Join.toggle_cons,Join.empty_toggle]
  simp

theorem monochrome {vs : List V} {c : V → Bool} {g : Graph V} {a b : V}
    (safe : Local vs g) (u : a ∈ vs) (v : b ∈ vs)
    {q : Bool} (constant : ∀ i ∈ vs, c i=q) : Join.rhs (repairing g a b) c=false := by
  rw [odd_side,constant a u,constant b v]
  have h : flips c g=false := by
    apply Join.toggle_all_false
    intro e m
    rw [constant _ (safe e m).1,constant _ (safe e m).2];simp
  rw [h];simp

theorem odd_separates {vs : List V} {c : V → Bool} {g : Graph V} {a b : V}
    (safe : Local vs g) (u : a ∈ vs) (v : b ∈ vs)
    (need : Join.rhs (repairing g a b) c=true) (k : Bool) : ∃ i ∈ vs, c i=k := by
  apply Classical.byContradiction
  intro missing
  have same (i) (m : i ∈ vs) : c i=(!k) := by
    have ne : c i≠k := fun e => missing ⟨_,m,e⟩
    cases k <;> cases f : c i <;> grind
  have e := monochrome safe u v same
  rw [e] at need;contradiction

theorem half_available {vs : List V} {l g : Graph V} {a b : V} {x : Edge V → Rat}
    (data : CutPoint vs l x) (safe : Local vs g) (u : a ∈ vs) (v : b ∈ vs) :
    Join.Feasible (repairing g a b) l (fun i => x i/2) := by
  refine ⟨fun i m => by have := data.nonneg i m;grind,?_⟩
  intro c need
  have h := data.large c (odd_separates safe u v need true) (odd_separates safe u v need false)
  have eq : Join.bill l (Join.cross (repairing g a b) c) (fun e => x e/2)=
      boundary l x c * (1/2) := by
    rw [boundary,←sum_scale]
    apply sumOn_congr
    intro e _
    simp only [Join.chooseOn,Join.cross,repairing,id_eq,edgeCut]
    grind
  rw [eq];grind

variable [DecidableEq V]

theorem odd_at (g : Graph V) (i : V) : flips (Join.point i) g=odd i g := by
  induction g with
  | nil => rfl
  | cons e l ih =>
    change ((Join.point i e.1 ^^ Join.point i e.2) ^^ flips (Join.point i) l)=_
    rw [ih,odd]
    unfold Join.point endsOdd;grind

theorem restored {l g : Graph V} {f : Edge V → Bool} {a b : V}
    (h : Join.Solves (repairing g a b) l f) :
    parity (g++l.filter f) a b := by
  intro i
  have eq := h (Join.point i)
  rw [odd_side,odd_at] at eq
  have q : flips (Join.point i) (l.filter f)=Join.left (repairing g a b) l f (Join.point i) := by
    unfold flips;rw [Join.toggle_filter];rfl
  rw [odd_at] at q
  rw [odd_join,q,eq]
  unfold Join.point endsOdd
  grind

theorem parity_half {vs all : List V} {l g : Graph V} {a b : V} {x w : Edge V → Rat}
    (full : ∀ i, i ∈ all) (nd : all.Nodup) (edges : l.Nodup)
    (cut : CutPoint vs l x) (safe : Local vs g) (u : a ∈ vs) (v : b ∈ vs)
    (pos : ∀ i ∈ l, 0 ≤ w i) :
    ∃ f : Edge V → Bool, parity (g++l.filter f) a b ∧ sumOn (l.filter f) w ≤ pay l x w/2 := by
  obtain ⟨f,t,k⟩ := Join.joins_below full nd edges (half_available cut safe u v) pos
  have eq : Join.weight l (fun i => x i/2) w=pay l x w/2 := by
    rw [pay,Rat.div_def,←sum_scale]
    apply sumOn_congr;intro i _;grind
  rw [eq] at k
  exact ⟨f,restored t,k⟩

end OnlineRTSP.Network
