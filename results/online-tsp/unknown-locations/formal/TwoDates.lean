import CommandTime

namespace UnknownLocations.Checkpoint
open OnlineRTSP (Machine Poly)
open OnlineRTSP.Bit OnlineRTSP.Stack
open Cost (fee bytes localBound)

-- A packet is the complete list of rows presented at one clock tick.
-- States idle / holding A / updated are finite control. The first reply
-- stores A alongside a standing schedule. The second rule receives the old reply paired with B.
def firstReply (f : First) := (f.A,f.normal)
def nextInput (g : Second) := (firstReply g.toFirst,g.B)
def charge {X Y : Type} [Codec X] [Codec Y] (x : X) (t : Nat) (y : Y) :=
  fee (bytes x).length t (bytes y).length

theorem bill {X Y : Type} [Codec X] [Codec Y] {x : X} {y : Y} {v : Machine}
    {t : Nat} {p : Poly} (go : v.Sends (bytes x) t (bytes y)) (bd : t ≤ p.atN (width x)) :
    charge x t y ≤ (localBound p).atN (width x) := by
  have z := go.writes
  change 1+4*width x+t+4*(bytes y).length ≤ 1+4*width x+5*p.atN (width x)
  omega

inductive Session (one two : Machine) : List Job → List Cmd → Nat → Prop where
  | idle : Session one two [] [] 1
  | receive (f : First) {i} :
      one.Sends (bytes f.A) i (bytes (firstReply f)) →
      Session one two f.A f.normal (1+charge f.A i (firstReply f))
  | update (g : Second) {i j} :
      one.Sends (bytes g.A) i (bytes (firstReply g.toFirst)) →
      two.Sends (bytes (nextInput g)) j (bytes g.agenda) →
      Session one two (g.A++g.B) g.agenda
        (1+charge g.A i (firstReply g.toFirst)+charge (nextInput g) j g.agenda)

def Fast (one two : Machine) (p : Poly) (l : List Job) (q : List Cmd) :=
  ∃ c, Session one two l q c ∧ c ≤ p.atN (width l)

theorem machines : ∃ one two p,
    Fast one two p [] [] ∧
    (∀ f : First, Fast one two p f.A f.normal) ∧
    (∀ g : Second, Fast one two p (g.A++g.B) g.agenda) := by
  have rows : Ready (fun f : First => width f.A) (fun f => encode f.A) First.A :=
    Ready.id (Bounded.base _)
  have both : Ready (fun g => width (nextInput g)) (fun g => encode (nextInput g)) nextInput :=
    Ready.id (Bounded.base _)
  obtain ⟨one,r,c1⟩ := Cost.output (rows.pair (first_time (f:=id) rows).normal)
  obtain ⟨two,s,c2⟩ := Cost.output (second_time (g:=id) both.fst.fst both.snd)
  let p := localBound r
  let q := localBound s
  let w := (1+p+q.substP (r+Poly.var+1))
  refine ⟨one,two,w,⟨1,.idle,?_⟩,?_,?_⟩
  · change 1 ≤ 1+p.atN _+_
    omega
  · intro f
    obtain ⟨t,run,cost⟩ := c1 f
    have a : charge f.A t (firstReply f) ≤ p.atN (width f.A) :=
      bill (x:=f.A) (y:=firstReply f) run cost
    refine ⟨_,.receive f run,?_⟩
    change _ ≤ 1+p.atN _+_
    omega
  · intro g
    obtain ⟨i,r1,b1⟩ := c1 g.toFirst
    obtain ⟨j,r2,b2⟩ := c2 g
    have a : charge g.A i (firstReply g.toFirst) ≤ p.atN (width g.A) :=
      bill (x:=g.A) (y:=firstReply g.toFirst) r1 b1
    have b : charge (nextInput g) j g.agenda ≤ q.atN (width (nextInput g)) :=
      bill (x:=nextInput g) (y:=g.agenda) r2 b2
    have small : width g.A ≤ width (g.A++g.B) := sub_width (List.sublist_append_left ..)
    have out : width (firstReply g.toFirst) ≤ i := r1.writes
    have frame : width (nextInput g) ≤ r.atN (width (g.A++g.B))+width (g.A++g.B)+1 := by
      have left := Nat.le_trans out (Nat.le_trans b1 (r.mono small))
      have right : width g.B ≤ width (g.A++g.B) := sub_width (List.sublist_append_right ..)
      unfold nextInput
      rw [width_pair];omega
    have bound := Nat.le_trans b (q.mono frame)
    have := p.mono small
    refine ⟨_,.update g r1 r2,?_⟩
    change _ ≤ 1+p.atN (width (g.A++g.B))+(q.substP (r+Poly.var+1)).atN (width (g.A++g.B))
    rw [Poly.subst_eval]
    change _ ≤ 1+p.atN (width (g.A++g.B))+q.atN (r.atN (width (g.A++g.B))+width (g.A++g.B)+1)
    omega

-- A packet at t precedes any dispatch at t. Preserve the physical
-- commands already started and replace the remaining queue.
def install (t : Rat) (old new : List Cmd) :=
  old.filter (fun x => decide (x.1 < t)) ++ new.filter (fun x => decide (t ≤ x.1))

theorem installed (g : Second) :
    install (date g.B) g.normal g.agenda = g.agenda := by
  have a := g.later
  have u : date g.B ≤ g.launch := by unfold Second.launch;grind
  unfold Second.agenda
  split
  · next early =>
    have n : ¬ g.pause < date g.B := by grind
    have w : ¬ date g.B ≤ date g.A := by grind
    simp only [install,First.normal,Second.fresh,First.firstCmd,headCmd,returnCmd,
      List.filter_cons,List.filter_nil,decide_eq_true_eq,a,n,w,early,↓reduceIte,
      List.cons_append,List.nil_append]
  · next late =>
    have b : g.pause < date g.B := by grind
    have w : ¬ date g.B ≤ date g.A := by grind
    simp only [install,Second.added,First.normal,First.firstCmd,headCmd,returnCmd,
      List.cons_append,List.nil_append,List.filter_cons,List.filter_nil,decide_eq_true_eq,
      a,b,w,late,u,↓reduceIte]

def Valid (one two : Machine) (p : Poly) (l : List Job) (q : List Cmd) (c : Rat) :=
  Fast one two p l q ∧ Runs l q depot c ∧ (labels q).Perm l ∧
    (∀ z ∈ q, Genuine z) ∧ 12*c ≤ 29*OPT l

def Online (one two : Machine) (p : Poly) :=
  Valid one two p [] [] 0 ∧
  (∀ f : First, Valid one two p f.A f.normal f.home ∧
    ∀ u, u < date f.A → active u f.normal = [] ∧ seen u f.normal = []) ∧
  (∀ g : Second, Valid one two p (g.A++g.B) g.agenda g.finish ∧
    install (date g.B) g.normal g.agenda = g.agenda ∧
    ∀ u, u < date g.B → active u g.agenda = active u g.normal ∧ seen u g.agenda = seen u g.normal)

theorem nonneg {l : List Job} (m : Calendar l) : 0 ≤ OPT l := by
  obtain ⟨_,o,h⟩ := (optimum l).1
  exact (h.times m.valid (.head _) o.subset).1

theorem U6 :
    ∃ one two p, Online one two p ∧
      ∀ l, Calendar l → few l → ∃ q c, Valid one two p l q c := by
  obtain ⟨one,two,p,a,b,d⟩ := machines
  have on : Online one two p := by
    have nil : 0 ≤ OPT [] := by
      obtain ⟨l,o,h⟩ := (optimum []).1
      have t := h.budget
      rw [o.eq_nil,walk,show dist depot depot = 0 by simp [dist]] at t
      grind
    refine ⟨⟨a,.idle,.refl _,by simp,by grind⟩,?_,?_⟩
    · intro f
      have r := f.usual (List.Subset.refl _)
      have := f.silent
      have := nonneg f.cal
      refine ⟨⟨b f,r,f.served,r.actual f.cal,by grind⟩,fun u h => ⟨f.empty u h,?_⟩⟩
      rw [r.trim f.cal,f.empty u h];rfl
    · intro g
      exact ⟨⟨d g,g.executes.1,g.executes.2,g.executes.1.actual g.all,g.bound⟩,
        installed g, fun _ h => g.causal h⟩
  refine ⟨one,two,p,on,?_⟩
  intro l m h
  rcases packets m h with rfl|⟨f,rfl⟩|⟨g,rfl⟩
  · exact ⟨_,_,on.1⟩
  · exact ⟨_,_,(on.2.1 f).1⟩
  · exact ⟨_,_,(on.2.2 g).1⟩

#print axioms U6
end UnknownLocations.Checkpoint
