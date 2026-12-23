import Candidate.Demands
namespace OnlineRTSP.Deterministic

/- Raw row format, least significant field first. The Python emitter verifies
   a two-sided conversion back to the frozen JSON labels and coefficients.
   40 bits multiplier, 6 bits kind, 4 times 6 bits parameters, 4 bits subset
   mask and 20 bits auxiliary millionths. Two high bits reserved. -/
def coef (x : Nat) := x%1099511627776
def kind (x : Nat) := (x >>> 40)%64
def f0 (x : Nat) := (x >>> 46)%64
def f1 (x : Nat) := (x >>> 52)%64
def f2 (x : Nat) := (x >>> 58)%64
def f3 (x : Nat) := (x >>> 64)%64
def mask (x : Nat) := (x >>> 70)%16
def rate (x : Nat) := (x >>> 74)%1048576
def stripes (x j : Nat) := (mask x >>> j)%2
def keepZero (x : Nat) : Bool :=
  ((stripes x 0 == 0) || (f0 x == 0)) &&
  ((stripes x 1 == 0) || (f1 x == 0)) &&
  ((stripes x 2 == 0) || (f2 x == 0)) &&
  ((stripes x 3 == 0) || (f3 x == 0))

def orderedLater (xs : List Nat) (i j : Nat) : Bool :=
  xs.contains j && (xs.idxOf i < xs.idxOf j)

def allowedTag (r : Request) (xs : List Nat) (x : Nat) : Bool :=
  let t := kind x
  let i := f0 x
  let z := f3 x
  if t < 3 then true  -- plain, oldtotal, reserve
  else if t = 3 then i < 4  -- cap
  else if t = 4 then i < r.menu.ask && !xs.contains i  -- miss
  else if t = 5 then xs.contains i  -- capLive
  else if t = 6 then r.child == some i  -- child
  else if t ≤ 9 then
    -- old, forest and kept
    (i ≤ 40) && (f1 x ≤ 40) && (f2 x ≤ 40) && (z ≤ 40) &&
      (0 < i+f1 x+f2 x+z) &&
      ((t != 9) || ((0 < mask x) && (mask x < 2^r.heads) && keepZero x))
  else if t ≤ 13 then
    -- mix, twig, tmix and ttwig
    (2 ≤ i) && (i ≤ r.heads) && (f1 x < i) && (f2 x ≤ 1) && (0 < z) && (z ≤ 20)
  else
    (0 < z) && (z ≤ 40) && xs.contains i &&
      -- 14-17: direct head families including fhead, 18-19: later, flater
      (((14 ≤ t) && (t ≤ 17)) ||
       ((18 ≤ t) && (t ≤ 19) && orderedLater xs i (f1 x)) ||
       -- 20: measured, 21-24: local, last, clocal, clast
       (t == 20) ||
       ((21 ≤ t) && (t ≤ 24) && (rate x ≤ 1000000) &&
          ((t%2 == 1) || (xs.getLast? == some i))) ||
       -- 25-30: geometric versions of 14-19
       ((25 ≤ t) && (t ≤ 28)) ||
       ((29 ≤ t) && (t ≤ 30) && orderedLater xs i (f1 x)))

def nextTerm (x : Nat) := x >>> 96
def firstTerm (x : Nat) := x%79228162514264337593543950336
def unpackCombo : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,x => if x=0 then [] else firstTerm x :: unpackCombo n (nextTerm x)

def packedOK (r : Request) (o : List Nat) : Nat → Nat → Nat → Bool
  | 0,x,acc => (x==0) && (0<acc) && (acc≤200000000000)
  | n+1,x,acc =>
    if x=0 then (0<acc) && (acc≤200000000000)
    else
      let w := firstTerm x
      (0 < coef w) && (coef w ≤ 100000000000) && allowedTag r o w &&
        packedOK r o n (nextTerm x) (acc + coef w)

theorem unpackCombo_bound {r : Request} {o : List Nat} {n x acc : Nat}
    (h : packedOK r o n x acc = true) :
    (∀ a ∈ unpackCombo n x, 0 < coef a ∧ coef a ≤ 100000000000 ∧ allowedTag r o a = true) ∧
    0 < acc + totalBits coef (unpackCombo n x) ∧
    acc + totalBits coef (unpackCombo n x) ≤ 200000000000 := by
  induction n generalizing x acc with
  | zero => simp [packedOK] at h; simp [unpackCombo,totalBits];omega
  | succ n ih =>
    by_cases e : x=0
    · simp [packedOK,e] at h;simp [unpackCombo,e,totalBits];omega
    · simp only [packedOK,e,ite_false,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
      obtain ⟨k,l,u⟩ := ih d
      simp only [unpackCombo,e,ite_false,totalBits]
      refine ⟨?_,by omega,by omega⟩
      intro v h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨a,b,c⟩
      · exact k v h

abbrev Pack := List Nat

def checkPack (r : Request) : List (List Nat) → Pack → Bool
  | [],[] => true
  | o::os,w::ws => packedOK r o 16 w 0 && checkPack r os ws
  | _,_ => false

def findWord (o : List Nat) : List (List Nat) → Pack → Option Nat
  | x::xs,y::ys => if o=x then some y else findWord o xs ys
  | _,_ => none

theorem finds {r : Request} {os : List (List Nat)} {ws : Pack} {o : List Nat}
    (h : checkPack r os ws = true) (m : o ∈ os) :
    ∃ w, findWord o os ws = some w ∧ packedOK r o 16 w 0 = true := by
  induction os generalizing ws with
  | nil => contradiction
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons y ys =>
      rw [checkPack,Bool.and_eq_true] at h
      rw [findWord]
      split
      · subst o;exact ⟨y,rfl,h.1⟩
      · exact ih h.2 ((List.mem_cons.mp m).resolve_left (by assumption))

def Supported (r : Request) (ws : Pack) (o : List Nat) : Prop :=
  ∃ w, findWord o (scenarios r.menu.ask) ws = some w ∧
    (∀ a ∈ unpackCombo 16 w, 0 < coef a ∧ coef a ≤ 100000000000 ∧ allowedTag r o a = true) ∧
    0 < totalBits coef (unpackCombo 16 w) ∧ totalBits coef (unpackCombo 16 w) ≤ 200000000000

theorem covers_actual {r : Request} {ws : Pack} {o : List Nat}
    (valid : checkPack r (scenarios r.menu.ask) ws = true)
    (possible : Reachable r.menu.ask o) : Supported r ws o := by
  obtain ⟨w,x,y⟩ := finds valid (reachable_covered possible)
  have h := unpackCombo_bound y
  exact ⟨w,x,h.1,by simpa using h.2⟩

abbrev Delivery := List Pack

def booksValid : List Request → Delivery → Bool
  | [],[] => true
  | a::as,w::ws => checkPack a (scenarios a.menu.ask) w && booksValid as ws
  | _,_ => false

theorem actual_exists {rs : List Request} {ds : Delivery} (v : booksValid rs ds = true)
    (r : Request) (m : r ∈ rs) (o : List Nat) (h : Reachable r.menu.ask o) :
    ∃ pkg ∈ ds, Supported r pkg o := by
  induction rs generalizing ds with
  | nil => contradiction
  | cons a as ih =>
    cases ds with
    | nil => contradiction
    | cons w ws =>
      rw [booksValid,Bool.and_eq_true] at v
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨w,List.mem_cons_self ..,covers_actual v.1 h⟩
      · obtain ⟨p,u,j⟩ := ih v.2 m
        exact ⟨p,.tail _ u,j⟩

end OnlineRTSP.Deterministic
