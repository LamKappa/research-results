import StaticCore.WeakLP
namespace OnlineRTSP.Stored

abbrev Table (I A : Type) := List (I × A)
variable {I A : Type}

def save (pool : List I) (f : I → A) : Table I A := pool.map (fun i => (i,f i))

def lookup [DecidableEq I] (outside : A) : Table I A → I → A
  | [],_ => outside
  | (i,a)::xs,j => if j=i then a else lookup outside xs j

theorem save_length (pool : List I) (f : I → A) :
    (save pool f).length=pool.length := List.length_map _

theorem saved [DecidableEq I] (outside : A) {pool : List I} {i : I} (m : i ∈ pool)
    (f : I → A) : lookup outside (save pool f) i=f i := by
  induction pool with
  | nil => contradiction
  | cons j l ih =>
    rw [save,List.map_cons,lookup]
    split
    · grind
    · exact ih ((List.mem_cons.mp m).resolve_left (by assumption))

theorem exact_table [DecidableEq I] {pool : List I} (all : ∀ i, i ∈ pool)
    (z : A) (f : I → A) : lookup z (save pool f)=f := funext (fun i => saved z (all i) _)

abbrev Grid (I A : Type) := Table I (Table I A)
def grid (pool : List I) (g : I → I → A) : Grid I A :=
  save pool (fun i => save pool (g i))
def fetch [DecidableEq I] (outside : A) (g : Grid I A) (i j : I) :=
  lookup outside (lookup [] g i) j

theorem fetch_grid [DecidableEq I] {pool : List I} (all : ∀ i, i ∈ pool)
    (z : A) (f : I → I → A) : fetch z (grid pool f) = f := by
  funext i j
  rw [fetch,grid,exact_table all]
  exact saved z (all j) _

open Polytope

structure MatrixState (I : Type) where
  center : Table I Rat
  shape : Grid I Rat

def write (pool : List I) (z : Ellipsoid I) : MatrixState I :=
  ⟨save pool z.center,grid pool z.shape⟩

variable [DecidableEq I] (pool l : List I)

def read (z : MatrixState I) : Ellipsoid I :=
  ⟨lookup 0 z.center,fetch 0 z.shape⟩

theorem lossless (all : ∀ i, i ∈ pool) (a : Ellipsoid I) :
    read (write pool a) = a := by
  simp only [read,write,exact_table all,fetch_grid all]

/-- The new direction and the new matrix are stored as lists of entries.
    No closure from a previous iteration is an element of MatrixState. -/
def adjustStored (r : Rat) (buffer : MatrixState I) (normal : Vec I) :=
  let v := lookup 0 (save pool normal)
  let a := read buffer
  let S := quad l a.shape v
  if r*r ≤ S then
    let k := pace l.length
    let h := lookup 0 (save pool (axis l a.shape v (rootScale r S) (k*r)))
    if safeDirection l a.shape h k r then
      some (write pool (advance a k h))
    else none
  else none

theorem same_adjustment (all : ∀ i, i ∈ pool) (r : Rat)
    (a : Ellipsoid I) (v : Vec I) :
    adjustStored pool l r (write pool a) v = (cutStep l r a v).map (write pool) := by
  simp only [adjustStored,lossless pool all,exact_table all,cutStep]
  split
  · split <;> rfl
  · rfl

def execute (r : Rat) (query : Separator I) : Nat → MatrixState I → Option (Table I Rat)
  | 0,_ => none
  | n+1,s =>
    match query (lookup 0 s.center) with
    | none => some s.center
    | some v => (adjustStored pool l r s v).bind (execute r query n)

def finiteSolver (r B : Rat) (sep : Separator I) : Option (Vec I) :=
  (execute pool l r sep (attempts l.length B r)
    (write pool (initial I l.length B))).map (lookup 0)

theorem execute_eq (all : ∀ i, i ∈ pool) (r : Rat) (sep : Separator I)
    (n : Nat) (a : Ellipsoid I) :
    (execute pool l r sep n (write pool a)).map (lookup 0) = iterate l r sep n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have c : lookup 0 (write pool a).center=a.center := exact_table all _ _
    rw [execute,c,iterate]
    cases sep a.center with
    | none => exact congrArg some c
    | some v =>
      simp only [same_adjustment pool l all]
      cases cutStep l r a v with
      | none => rfl
      | some b => exact ih b

theorem solver_eq (all : ∀ i, i ∈ pool) (r B : Rat) (sep : Separator I) :
    finiteSolver pool l r B sep = solve l r B sep := execute_eq pool l all r sep _ _

omit [DecidableEq I] in
theorem exact_rows (z : Ellipsoid I) :
    (write pool z).center.length = pool.length ∧
    (write pool z).shape.length=pool.length ∧
    ∀ row ∈ (write pool z).shape, row.2.length=pool.length := by
  refine ⟨save_length ..,save_length ..,?_⟩
  intro pair m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact save_length ..

end OnlineRTSP.Stored
