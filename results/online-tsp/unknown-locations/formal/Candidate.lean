import Std
/- Closed online point requests. The type of a row contains no later rows.
   The depot is index zero. Delivery decisions use only the accumulated jobs.
   Time and distance are exact rationals. -/
namespace UnknownLocations
structure Job where
  id : Nat
  time : Rat
  row : List Rat
deriving DecidableEq, Repr

def depot : Job := ⟨0, 0, []⟩
def dist (x y : Job) : Rat :=
  if x.id = y.id then 0
  else if x.id < y.id then y.row[x.id]?.getD 0 else x.row[y.id]?.getD 0

def walk (x : Job) : List Job → Rat
  | [] => dist x depot
  | y :: ys => dist x y + walk y ys

abbrev Planner := List Job → List Job
structure Trip where
  start : Rat
  order : List Job
deriving Repr, DecidableEq

def Trip.finish (f : Trip) := f.start + walk depot f.order
structure State where
  log : List Trip
  cut : Rat
  home : Rat
  last : Rat
  pending : List Job
deriving Repr, DecidableEq

def init : State := ⟨[],0,0,0,[]⟩
def alarm (r : Rat) (F : Planner) (s : State) : Rat :=
  max s.last (max s.home (walk depot (F s.pending) / r))

def next (r : Rat) (F : Planner) (s : State) : Trip :=
  ⟨alarm r F s, F s.pending⟩

-- Book a nonempty trip in chronological order. The log is for analysis.
def book (r : Rat) (F : Planner) (s : State) : State :=
  let f := next r F s
  ⟨s.log ++ [f], f.start, f.finish, f.start, []⟩

def add (s : State) (x : Job) : State :=
  { s with last := max s.last x.time, pending := s.pending ++ [x] }

-- An alarm at the very time of an arrival does not fire before the arrival.
def step (r : Rat) (F : Planner) (s : State) (x : Job) : State :=
  if s.pending ≠ [] ∧ alarm r F s < x.time then add (book r F s) x else add s x

def settle (r : Rat) (F : Planner) (s : State) : State :=
  if s.pending = [] then s else book r F s

def run (r : Rat) (F : Planner) (xs : List Job) : State :=
  settle r F (xs.foldl (step r F) init)

def visible (t : Rat) (fs : List Trip) := fs.filter (fun f => decide (f.start ≤ t))

variable {r t : Rat} {F : Planner} {x : Job} {s : State}

theorem tie (eq : x.time = alarm r F s) : step r F s x = add s x := by
  unfold step
  rw [ite_eq_right (by grind)]

theorem visible_add (h : t < x.time) :
    visible t (settle r F (add s x)).log = visible t s.log := by
  have hn : (add s x).pending ≠ [] := by simp [add]
  have ht : ¬(next r F (add s x)).start ≤ t := by
    simp only [next, alarm, add]
    grind
  rw [settle, ite_eq_right hn]
  simp [book,visible,ht]
  <;> rfl

theorem visible_step (h : t < x.time) :
    visible t (settle r F (step r F s x)).log = visible t (settle r F s).log := by
  unfold step
  split
  · next a => rw [visible_add h]; simp [settle, a.1]
  · next a =>
    rw [visible_add h]
    by_cases b : s.pending = []
    · simp [settle,b]
    · have ht : ¬(next r F s).start ≤ t := by simp only [next]; grind
      simp [settle,b,book,visible,ht]

theorem future (xs : List Job) (h : ∀ y ∈ xs, t < y.time) :
    visible t (settle r F (xs.foldl (step r F) s)).log =
    visible t (settle r F s).log := by
  induction xs generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih (fun y hy => h y (by simp [hy])), visible_step (h a (by simp))]

theorem causal (past later : List Job) (h : ∀ y ∈ later, t < y.time) :
    visible t (run r F (past ++ later)).log = visible t (run r F past).log := by
  unfold run
  rw [List.foldl_append, future later h]

theorem alarm_spec (p : 1 ≤ r) (u : Rat) :
    alarm r F s ≤ u ↔ s.last ≤ u ∧ s.home ≤ u ∧ walk depot (F s.pending) ≤ r*u := by
  let L := walk depot (F s.pending)
  have hr : 0 < r := by grind
  have a := Rat.div_mul_cancel (a:=L) (b:=r) (by grind)
  have aux : L/r ≤ u ↔ L ≤ r*u := by
    constructor
    · intro b
      have := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ r by grind)
      grind
    · intro b
      apply Rat.le_of_mul_le_mul_right _ hr
      grind
  change max s.last (max s.home (L/r)) ≤ u ↔ _ ∧ _ ∧ L ≤ r*u
  grind

theorem final_bound (C start cut L : Rat)
    (p : 1 ≤ r) (h : start ≤ C ∨ start ≤ cut+r*cut)
    (g : L ≤ r*C) (d : cut ≤ C) (f : L ≤ 2*(C-cut)) :
    start + L ≤ (1+r)*C := by
  have := Rat.mul_nonneg (show 0 ≤ r-1 by grind) (show 0 ≤ C-cut by grind)
  grind


-- Time-stamped itineraries include early motion and waiting. A comparison can
-- wait after returning as well. Repeated sites carry distinct job labels.
inductive Timed (C : Rat) : Job → Rat → List Job → Prop where
  | done {z t} : t + dist z depot ≤ C → Timed C z t []
  | serve {z t y u ys} : t + dist z y ≤ u → y.time ≤ u →
      Timed C y u ys → Timed C z t (y :: ys)

variable {C : Rat} {A B ys : List Job} {z : Job}

theorem Timed.budget (h : Timed C z t ys) : t + walk z ys ≤ C := by
  induction h with
  | done a => exact a
  | serve a _ _ ih => rw [walk]; grind

def Nonneg (A : List Job) : Prop :=
  ∀ a ∈ depot :: A, ∀ b ∈ depot :: A, 0 ≤ dist a b

theorem Timed.times (h : Timed C z t ys) (d : Nonneg A)
    (hz : z ∈ depot :: A) (sub : ys ⊆ A) :
    t ≤ C ∧ ∀ a ∈ ys, a.time ≤ C := by
  induction h with
  | done a =>
    have := d _ hz depot (by simp)
    exact ⟨by grind, by simp⟩
  | @serve w t y u l a b _ ih =>
    have hy : y ∈ depot :: A := List.mem_cons.mpr (.inr (sub (by simp)))
    have hw := d w hz y hy
    obtain ⟨hu,hh⟩ := ih hy (fun _ h => sub (List.mem_cons.mpr (.inr h)))
    exact ⟨by grind, by intro i hi; cases List.mem_cons.mp hi with
                     | inl e => subst i; grind
                     | inr e => exact hh _ e⟩

-- An open path pays no depot-to-first leg.
def tailCost : List Job → Rat
  | [] => 0
  | x :: l => walk x l

theorem Timed.suffix (h : Timed C z t ys) (hn : B ≠ [])
    (sub : B ⊆ ys) (late : ∀ a ∈ B, c ≤ a.time) :
    ∃ l : List Job, B ⊆ l ∧ l ⊆ ys ∧ tailCost l ≤ C-c := by
  induction h with
  | done =>
    cases B with
    | nil => contradiction
    | cons x xs => have bad := sub (List.mem_cons_self (a:=x) (l:=xs)); simp at bad
  | @serve _ _ y u l _ b h ih =>
    by_cases hmem : y ∈ B
    · refine ⟨y :: l, sub, fun _ h => h, ?_⟩
      have := h.budget
      have := late y hmem
      rw [tailCost]
      grind
    · have sub' : B ⊆ l := by
        intro x hx
        rcases List.mem_cons.mp (sub hx) with e|e
        · exact False.elim (hmem (e ▸ hx))
        · exact e
      obtain ⟨l',hb,hl,hc⟩ := ih sub'
      exact ⟨l',hb,fun _ h => List.mem_cons.mpr (.inr (hl h)),hc⟩

-- These are static obligations, without clock, release or online parameters.
-- Restricting to a valid request history is essential for the distance rows.
structure Static (r : Rat) (F : Planner) (A : List Job) : Prop where
  perm : ∀ B ⊆ A, B.Nodup → (F B).Perm B
  circle : ∀ B ⊆ A, B.Nodup → ∀ l ⊆ A, B ⊆ l → walk depot (F B) ≤ r * walk depot l
  path : ∀ B ⊆ A, B.Nodup → ∀ l ⊆ A, B ⊆ l → walk depot (F B) ≤ 2 * tailCost l

-- The next layer derives both online charges from actual service times.
structure Price (r : Rat) (F : Planner) (A : List Job) (C : Rat) : Prop where
  pos : 1 ≤ r
  zero : 0 ≤ C
  due : ∀ a ∈ A, a.time ≤ C
  large : ∀ B ⊆ A, B.Nodup → walk depot (F B) ≤ r*C
  small : ∀ B ⊆ A, B.Nodup → B ≠ [] → ∀ c, (∀ a ∈ B, c ≤ a.time) →
      walk depot (F B) ≤ 2*(C-c)

theorem offline_charge (p : 1 ≤ r) (D : Nonneg A) (S : Static r F A)
    (hp : ys.Perm A) (off : Timed C depot 0 ys) : Price r F A C := by
  have sub : ys ⊆ A := fun _ h => hp.mem_iff.mp h
  have rev : A ⊆ ys := fun _ h => hp.mem_iff.mpr h
  obtain ⟨hc,ht⟩ := off.times D (by simp) sub
  refine ⟨p,hc,fun a ha => ht a (rev ha),?_,?_⟩
  · intro B sb nd
    have h := S.circle B sb nd ys sub (sb.trans rev)
    have hh := off.budget
    have := Rat.mul_le_mul_of_nonneg_left (show walk depot ys ≤ C by grind)
      (show 0 ≤ r by grind)
    grind
  · intro B sb nd hn c late
    obtain ⟨l,bl,ly,e⟩ := off.suffix hn (sb.trans rev) late
    have := S.path B sb nd l (ly.trans sub) bl
    grind

-- A trace checks the actual job order, the start after return, availability
-- of every job at launch, and the threshold on the very same trip.
inductive Trace (r : Rat) : List Trip → Rat → Prop where
  | empty : Trace r [] 0
  | push {l a f} : Trace r l a → a ≤ f.start → f.order ≠ [] →
      (∀ x ∈ f.order, x.time ≤ f.start) → walk depot f.order ≤ r*f.start →
      Trace r (l ++ [f]) f.finish

def served (s : State) := s.log.flatMap Trip.order ++ s.pending

structure Good (r : Rat) (A : List Job) (C : Rat) (s : State) (rem : List Job) : Prop where
  trace : Trace r s.log s.home
  covers : (served s ++ rem).Perm A
  upper : ∀ x ∈ s.pending, x.time ≤ s.last
  lower : ∀ x ∈ s.pending, s.cut ≤ x.time
  fresh : ∀ x ∈ rem, s.cut ≤ x.time
  age : rem ≠ [] → s.last ≤ C
  active : s.pending ≠ [] → s.last ≤ C
  rate : s.home ≤ s.cut + r*s.cut
  bound : s.home ≤ (1+r)*C

variable {rem : List Job}

theorem Good.addJob (g : Good r A C s (x :: rem)) (pr : Price r F A C) :
    Good r A C (add s x) rem := by
  have h := g.age (by simp)
  have hx : x ∈ A := g.covers.subset (by simp)
  have hu := pr.due x hx
  have hf := g.fresh x (by simp)
  refine ⟨g.trace, ?_, ?_, ?_, ?_, ?_, ?_, g.rate,g.bound⟩
  · simpa [served, add, List.append_assoc] using g.covers
  · intro y hy
    simp only [add, List.mem_append, List.mem_singleton] at hy
    change y.time ≤ max s.last x.time
    rcases hy with hy|hy
    · have := g.upper y hy; grind
    · subst y; grind
  · intro y hy
    simp only [add, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy|hy
    · exact g.lower y hy
    · subst y; exact hf
  · exact fun y hy => g.fresh y (List.mem_cons.mpr (.inr hy))
  · intro _; change max s.last x.time ≤ C; grind
  · intro _; change max s.last x.time ≤ C; grind

theorem Good.launch (g : Good r A C s rem) (pr : Price r F A C)
    (pf : ∀ B ⊆ A, B.Nodup → (F B).Perm B)
    (nd : A.Nodup) (n : s.pending ≠ [])
    (before : ∀ y ∈ rem, alarm r F s < y.time) :
    Good r A C (book r F s) rem := by
  have sub := (List.subset_append_right (s.log.flatMap Trip.order) s.pending).trans
    ((List.subset_append_left (served s) rem).trans g.covers.subset)
  have dn := (List.nodup_append.mp (List.nodup_append.mp
    (g.covers.nodup_iff.mpr nd)).1).2.1
  have pm := pf s.pending sub dn
  have late := g.active n
  have h := pr.large _ sub dn
  have ll := pr.small _ sub dn n s.cut g.lower
  have hs : s.cut ≤ C := by
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ n
    have := g.lower _ hy
    have := pr.due y (sub hy)
    grind
  have atstart := (alarm_spec (F:=F) (s:=s) pr.pos (alarm r F s)).mp (by grind)
  have startub : alarm r F s ≤ C ∨ alarm r F s ≤ s.cut+r*s.cut := by
    by_cases hc : s.home ≤ C
    · exact .inl ((alarm_spec pr.pos _).mpr ⟨late,hc,h⟩)
    · have hm := Rat.mul_le_mul_of_nonneg_left (show C ≤ s.home by grind)
        (show 0 ≤ r by have := pr.pos; grind)
      have au : alarm r F s ≤ s.home :=
        (alarm_spec pr.pos _).mpr ⟨by grind,by grind,by grind⟩
      have := g.rate
      exact .inr (by grind)
  have endub := final_bound C (alarm r F s) s.cut _ pr.pos startub h hs ll
  refine ⟨?_,?_,by simp [book],by simp [book],?_,?_,by simp [book],?_,endub⟩
  · apply Trace.push g.trace (f:=next r F s) atstart.2.1 _ _ atstart.2.2
    · change F s.pending ≠ []
      intro he
      have hl := pm.length_eq
      simp [he] at hl
      exact n (List.length_eq_zero_iff.mp hl.symm)
    · intro y hy
      have h1 := g.upper y (pm.subset hy)
      change y.time ≤ alarm r F s
      grind
  · have pp := (pm.append_left (s.log.flatMap Trip.order)).append_right rem
    simpa [book, served, next] using pp.trans g.covers
  · intro y hy
    exact Rat.le_of_lt (before _ hy)
  · intro ne
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
    have hx : y ∈ A := g.covers.subset (by simp [hy])
    have := before _ hy
    have := pr.due _ hx
    change alarm r F s ≤ C
    grind
  · change alarm r F s + walk depot (F s.pending) ≤ alarm r F s + r * alarm r F s
    grind

def Sorted (xs : List Job) := xs.Pairwise (fun x y => x.time ≤ y.time)

theorem Good.process (g : Good r A C s rem) (pr : Price r F A C)
    (pf : ∀ B ⊆ A, B.Nodup → (F B).Perm B)
    (nd : A.Nodup) (so : Sorted rem) :
    Good r A C (settle r F (rem.foldl (step r F) s)) [] := by
  induction rem generalizing s with
  | nil =>
    simp only [List.foldl_nil, settle]
    by_cases n : s.pending = []
    · simpa [n] using g
    · simpa [n] using g.launch pr pf nd n (by simp)
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp so
    rw [List.foldl_cons]
    apply ih _ tail
    unfold step
    split
    · next h =>
      have early : ∀ y ∈ x :: xs, alarm r F s < y.time := by
        intro y hy
        rcases List.mem_cons.mp hy with e|e
        · subst y; exact h.2
        · have : x.time ≤ y.time := head y e
          grind
      exact (g.launch pr pf nd h.1 early).addJob pr
    · exact g.addJob pr

theorem resolved (F : Planner) (r : Rat) (A : List Job) :
    (run r F A).pending = [] := by
  unfold run settle
  split
  · assumption
  · rfl

theorem controller (p : 1 ≤ r) (nd : A.Nodup) (so : Sorted A)
    (nt : ∀ x ∈ A, 0 ≤ x.time) (D : Nonneg A) (S : Static r F A)
    (hp : ys.Perm A) (off : Timed C depot 0 ys) :
    Trace r (run r F A).log (run r F A).home ∧
    ((run r F A).log.flatMap Trip.order).Perm A ∧
    (run r F A).home ≤ (1+r)*C := by
  have pr := offline_charge p D S hp off
  have z := pr.zero
  have ini : Good r A C init A := by
    refine ⟨Trace.empty,?_,by simp [init],by simp [init],nt,fun _ => z,
      by simp [init],?_,?_⟩
    · simp [served,init]
    · simp [init]; grind
    · exact Rat.mul_nonneg (by grind) z
  have out : Good r A C (run r F A) [] := ini.process pr S.perm nd so
  exact ⟨out.trace, by simpa [served, resolved] using out.covers, out.bound⟩

theorem five_halves (nd : A.Nodup) (so : Sorted A)
    (nt : ∀ x ∈ A, 0 ≤ x.time) (D : Nonneg A) (S : Static (3/2) F A)
    (hp : ys.Perm A) (off : Timed C depot 0 ys) :
    2 * (run (3/2) F A).home ≤ 5*C := by
  have h := (controller (by grind) nd so nt D S hp off).2.2
  grind

theorem count (tr : Trace r l u) :
    l.length ≤ (l.flatMap Trip.order).length := by
  induction tr with
  | empty => simp
  | @push l a f h _ ne _ _ ih =>
    have : f.order.length ≠ 0 := fun h => ne (List.length_eq_zero_iff.mp h)
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_cons,List.length_nil,List.append_nil]
    omega

end UnknownLocations

-- Regression only: identity order, not used as a static approximation.
namespace UnknownLocations
def sample : List Job :=
  [⟨1,0,[3]⟩, ⟨2,4,[2,1]⟩, ⟨3,5,[1,2,1]⟩]

def demo (xs : List Job) :=
  (run (3/2) id xs).log.map (fun f => (f.start, f.order.map Job.id, f.finish))

#eval demo []
#eval demo sample
#eval demo [⟨1,0,[3]⟩, ⟨2,1,[8,5]⟩]
#eval demo [⟨1,0,[0]⟩, ⟨2,0,[0,0]⟩]
#print axioms tie
#print axioms causal
#print axioms alarm_spec
#print axioms Timed.suffix
#print axioms offline_charge
#print axioms controller
#print axioms five_halves
#print axioms count
end UnknownLocations
