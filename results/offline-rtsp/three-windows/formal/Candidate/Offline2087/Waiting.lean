import Candidate.Offline2087.Physical

/-! A precision note for the last sentence of §8.5. Direct execution
decreases travel and total time weakly, while waiting by itself can
increase, even for the same order on the same metric. -/
namespace Offline2087.Waiting
open OnlineRTSP
variable {n : Nat}

def moveTime (d : Data n) (p : Pose n) : Step n → Rat
  | .move y => d.dist p.site y
  | _ => 0
def pauseTime (p : Pose n) : Step n → Rat
  | .wait b => b-p.now
  | _ => 0
def bill (d : Data n) (charge : Pose n → Step n → Rat) (p : Pose n) : Path n → Rat
  | [] => 0
  | e::l => charge p e+bill d charge (next d p e) l
def travel (d : Data n) (l : Path n) := bill d (moveTime d) (start n) l
def waiting (d : Data n) (l : Path n) := bill d pauseTime (start n) l
def work (d : Data n) : List (Fin n) → Rat
  | [] => 0
  | i::l => d.work i+work d l
def legs (d : Data n) (x : Site n) : List (Fin n) → Rat
  | [] => d.dist x none
  | i::l => d.dist x (some i)+legs d (some i) l

theorem balance (d : Data n) (p : Pose n) (l : Path n) :
    (arrive d p l).now=p.now+bill d (moveTime d) p l+bill d pauseTime p l+work d (jobs l) := by
  induction l generalizing p with
  | nil => simp [arrive_nil,bill,jobs,work,Rat.add_zero]
  | cons e l ih =>
    rw [arrive_cons,ih,bill,bill]
    cases e <;> simp only [jobs,work,next,moveTime,pauseTime] <;> grind

theorem total (d : Data n) (l : Path n) :
    elapsed d l=travel d l+waiting d l+work d (jobs l) := by
  rw [elapsed,balance,show (start n).now=0 by rfl,Rat.zero_add] <;> rfl

theorem direct_bill (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) (l : List (Fin n)) :
    bill d (moveTime d) ⟨x,t⟩ (direct d r x t l)=legs d x l := by
  induction l generalizing x t with
  | nil => simp [bill,moveTime,direct,legs,Rat.add_zero]
  | cons i l ih =>
    simp only [direct,legs,bill,moveTime,next,Rat.zero_add,ih]

theorem paid {d : Data n} {r : Calendar n} {p : Pose n} {l : Path n}
    (h : ran d r p l) (e : (arrive d p l).site=none) (x : Site n) :
    legs d x (jobs l)≤d.dist x p.site+bill d (moveTime d) p l := by
  induction l generalizing p x with
  | nil => rw [arrive_nil] at e;rw [jobs,legs,bill,e,Rat.add_zero];exact Rat.le_refl
  | cons a l ih =>
    obtain ⟨ok,k⟩ := h
    rw [arrive_cons] at e
    cases a with
    | move y =>
      have q := ih k e x
      have := d.tri x p.site y
      simp only [jobs,bill,moveTime,next] at q ⊢;grind
    | wait t =>
      simpa only [jobs,bill,moveTime,Rat.zero_add,next] using ih k e x
    | serve i =>
      have u : p.site=some i := ok.1
      have q := ih k e (some i)
      simp only [jobs,bill,moveTime,legs,next,u,d.diag] at q ⊢;grind

def tighten (d : Data n) (r : Calendar n) (l : Path n) := direct d r none 0 (jobs l)
theorem correction {d : Data n} {r : Calendar n} {l : Path n} (h : Feasible d r l) :
    let k := tighten d r l
    Feasible d r k ∧ jobs k=jobs l ∧ travel d k≤travel d l ∧
      travel d k+waiting d k≤travel d l+waiting d l ∧ elapsed d k≤elapsed d l := by
  obtain ⟨a,b⟩ := direct_feasible d r h.2.2
  have f : elapsed d (tighten d r l)≤elapsed d l := Rat.le_trans (by rw [tighten,b];exact Rat.le_refl) (direct_le h)
  have same : jobs (tighten d r l)=jobs l := (direct_spec ..).2.1
  refine ⟨a,same,?_,?_,f⟩
  · have eq : travel d (tighten d r l)=legs d none (jobs l) := direct_bill d r none 0 _
    have price := paid h.1 h.2.1 none
    rw [show (start n).site=none by rfl,d.diag,Rat.zero_add] at price
    change travel d (tighten d r l) ≤ travel d l
    rw [eq];exact price
  · rw [total,total,same] at f
    exact Rat.add_le_add_right.mp f

def coordinate : Site 2 → Rat
  | none => 0
  | some i => if i.val=0 then 1 else -1/2
def dist (a b : Rat) := max (a-b) (b-a)
def line : Data 2 where
  dist i j := dist (coordinate i) (coordinate j)
  work _ := 0
  diag _ := by unfold dist;grind
  symm _ _ := by unfold dist;grind
  nonneg _ _ := by unfold dist;grind
  tri _ _ _ := by unfold dist;grind
  work_nonneg _ := Rat.le_refl
def later : Calendar 2 := fun i => if i.val=0 then 100 else 0
def detour : Path 2 :=
  [.move (some 1),.move (some 0),.wait 100,.serve 0,
   .move (some 1),.serve 1,.move (some 0),.move none]

theorem example_valid : Feasible line later detour := by
  refine ⟨?_,rfl,?_⟩
  · simp only [detour,ran,allowed,next,start]
    decide +kernel
  · change Full ([0,1] : List (Fin 2));unfold Full;decide +kernel

theorem extra_wait :
    let v := tighten line later detour
    (∀ i, 0≤later i) ∧ Feasible line later detour ∧ Feasible line later v ∧
      jobs v=jobs detour ∧ travel line detour=6 ∧ travel line v=3 ∧
      waiting line detour=98 ∧ waiting line v=99 ∧
      elapsed line detour=104 ∧ elapsed line v=102 := by
  have p := correction example_valid
  refine ⟨fun i => by unfold later;split <;> grind,example_valid,p.1,p.2.1,?_⟩
  decide +kernel

end Offline2087.Waiting
