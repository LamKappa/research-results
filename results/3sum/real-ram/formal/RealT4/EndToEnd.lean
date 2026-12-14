import RealT4.PrintedCost

/-!
End-to-end interfaces with a stream of returned answers. The verifier never
supplies an output or a memory image to the solving program. Fixed input and
output symbols are kept as ordinary Lean lists. Each stored/printed cell
has constant arity. The finite sum ranges over bit strings for a fixed input.
-/
noncomputable section
namespace RealT4.EndToEnd
open RealT4.Board RealT4.Machine RealT4.Schedule RealT4.Probability RealT4.Print

variable {X : Type} [Fmt X]

abbrev RandomProgram (X : Type) [Fmt X] := Code (ℕ × X × Random.Tape) (List Answer)
abbrev FixedProgram (X : Type) [Fmt X] := Code (ℕ × X) (List Answer)

def randomOut (p : RandomProgram X) (n : ℕ) (x : X) (s : List Bool) :=
  physical p n x (Flip.rows n s)
def randomAnswers (p : RandomProgram X) (n : ℕ) (x : X) (s : List Bool) :=
  (answers (randomOut p n x s)).data
def randomTime (p : RandomProgram X) (n : ℕ) (x : X) (s : List Bool) :=
  time p n x (Flip.rows n s) + (answers (randomOut p n x s)).cost

def fixedOut (p : FixedProgram X) (n : ℕ) (x : X) := Phys.start p (n,x)
def fixedAnswers (p : FixedProgram X) (n : ℕ) (x : X) :=
  (answers (fixedOut p n x)).data
def fixedTime (p : FixedProgram X) (n : ℕ) (x : X) :=
  (fixedOut p n x).cost + (answers (fixedOut p n x)).cost

def outputOK (w n : ℕ) (o : Phys.Out) :=
  Sound (wordCap n w) o.heap ∧ o.heap.next ≤ wordCap n w ∧ o.ptr < o.heap.next

def ZeroError (p : RandomProgram X) (spec : X → List Answer → Prop)
    (w n : ℕ) (x : X) (s : List Bool) : Prop :=
  spec x (randomAnswers p n x s) ∧
  outputOK w n (randomOut p n x s) ∧
  Flip.draws n ≤ randomTime p n x s ∧ randomTime p n x s ≤ wordCap n w

def LasVegas (p : RandomProgram X) (allowed : ℕ → X → Prop)
    (spec : X → List Answer → Prop) : Prop :=
  ∃ w b : ℕ, ∀ n x, allowed n x →
    headerSafe n w ∧
    (∀ bits : ℕ → Bool, ZeroError p spec w n x (Flip.supply n bits)) ∧
    (∀ s, s ∈ Flip.space n ↔ s.length=Flip.draws n) ∧
    (Flip.space n).Nodup ∧ (Flip.space n).length=2^Flip.draws n ∧
    (∀ s ∈ Flip.space n, ZeroError p spec w n x s) ∧
    (total (Flip.space n) (randomTime p n x))^2 ≤
      (2^Flip.draws n)^2 * (n+1)^3 * slack n^b

def WorstCase (p : FixedProgram X) (allowed : ℕ → X → Prop)
    (spec : X → List Answer → Prop) : Prop :=
  ∃ w b : ℕ, ∀ n x, allowed n x →
    spec x (fixedAnswers p n x) ∧
    outputOK w n (fixedOut p n x) ∧ fixedTime p n x ≤ wordCap n w ∧
    (fixedTime p n x)^3 ≤ (n+1)^5 * slack n^b

theorem output {w n : ℕ} {o : Phys.Out} {y : List Answer} (f : Finished n w o y) :
    outputOK (w+100) n o :=
  let le := cap_mono n (Nat.le_add_right w 100)
  ⟨widen_heap f.2.1 le,f.2.2.trans le,f.1.lt⟩

theorem randomize {p : RandomProgram X} {allowed : ℕ → X → Prop}
    {spec : X → List Answer → Prop}
    (len : ∀ n x, allowed n x → ∀ y, spec x y → y.length ≤ n)
    (prog : ∃ w b : ℕ, ∀ n x, allowed n x → VegasAt p spec n x w b) :
    LasVegas p allowed spec := by
  obtain ⟨w,b,h⟩ := prog
  refine ⟨w+100,b+10,?_⟩
  intro n x hx
  obtain ⟨_,_,tr,bound⟩ := h n x hx
  have stable : ∀ s ∈ Flip.space n, ZeroError p spec (w+100) n x s := by
    intro s hs
    obtain ⟨hb,ht,y,ok,fin⟩ := tr _ (Flip.flat hs).1
    have hc : randomAnswers p n x s=y := (read_ok fin).1
    have used := clock _ fin (len _ _ hx _ ok)
    refine ⟨by rw [hc];exact ok,output fin,?_,absorb_box ht used⟩
    exact (Flip.draws_eq n).le.trans (hb.trans (Nat.le_add_right _ _))
  have sp := Flip.space_ok n
  refine ⟨header_safe (by omega),fun s => stable _ (Flip.supply_ok n s),sp.2.2.2,sp.1,sp.2.1,stable,?_⟩
  let T := fun s => time p n x (Flip.rows n s)
  let A := fun s => (answers (randomOut p n x s)).cost
  let l := Flip.space n
  have hp : total l T = total (plans n) (time p n x) := by
    have he := total_perm (Flip.perm n) (time p n x)
    rwa [total_map] at he
  have he : total l A ≤ l.length * (16*(n+1)) := by
    rw [←total_const]
    refine total_le ?_
    intro s hs
    obtain ⟨_,_,y,ok,fin⟩ := tr _ (Flip.flat hs).1
    exact clock _ fin (len n x hx _ ok)
  have hu : (plans n).length=2^Flip.draws n := by rw [plans_eq,paths_size,Flip.draws_eq]
  rw [hu] at bound
  change (total l (fun s => T s + A s))^2 ≤ _
  rw [total_sum,hp]
  exact absorb_square bound (by rw [←sp.2.1];exact he)

theorem fix {p : FixedProgram X} {allowed : ℕ → X → Prop}
    {spec : X → List Answer → Prop}
    (len : ∀ n x, allowed n x → ∀ y, spec x y → y.length ≤ n)
    (prog : ∃ w b : ℕ, ∀ n x, allowed n x → DeterministicAt p spec n x w b) :
    WorstCase p allowed spec := by
  obtain ⟨w,b,h⟩ := prog
  refine ⟨w+100,b+15,?_⟩
  intro n x hx
  obtain ⟨⟨y,ok,fin⟩,hm,ht⟩ := h n x hx
  have hc : fixedAnswers p n x=y := (read_ok fin).1
  have he := clock _ fin (len n x hx y ok)
  exact ⟨by rw [hc];exact ok,output fin,absorb_box hm he,absorb_cube ht he⟩

end RealT4.EndToEnd
