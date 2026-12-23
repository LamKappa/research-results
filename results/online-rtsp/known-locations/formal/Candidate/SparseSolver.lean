import Candidate.PrefixProof
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}

variable {N M j : Nat} {prev small : Solver V}

def gapPlans (P : Rules V) (X : List V) (small : Solver V) (k : Nat) :=
  X.flatMap fun o => X.flatMap fun v =>
    let c := side (P.space.d o) v
    combine k (small (X.filter c)) (small (X.filter (fun x => !c x)))

theorem gap_safe (h : Safe P small) :
    Sound P X (gapPlans P X small k) := by
  intro t m
  obtain ⟨o,_,u⟩ := List.mem_flatMap.mp m
  obtain ⟨v,_,y⟩ := List.mem_flatMap.mp u
  let c := side (P.space.d o) v
  exact sound_combine (h _) (h _) (List.filter_append_perm c X) k t y

theorem gap_hit (proof : Supports P X k N β small) (nd : X.Nodup) (law : Legal P X (w,r))
    (size : w.length ≤ k+1) (room : slots X (w,r) ≤ N)
    {o y : V} (root : o ∈ X) (item : y ∈ X)
    (p : 0<(X.filter (side (P.space.d o) y)).length)
    (q : 0<(X.filter (fun v => !side (P.space.d o) y v)).length)
    (none : countCross (side (P.space.d o) y) w=0) :
    Simulates P X (w,r) (β*work P.space w) (gapPlans P X small (k+1)) := by
  let c := side (P.space.d o) y
  obtain ⟨a,b,e,z⟩ := divide c w
  obtain ⟨_,left,right,paid⟩ := divide_free law.route size p q none z
  have eq := slots_split (X:=X) (r:=r) z
  rw [eq] at room
  have first := proof List.filter_sublist.subset (nd.filter _) (law.restrict z.first) left (by omega)
  have second := proof List.filter_sublist.subset (nd.filter _) (law.restrict z.second) right (by omega)
  have t := simulate_combine z first second (k:=k+1) (by rw [z.pieces,none];omega)
  rw [paid,Rat.mul_add]
  exact t.add (fun _ m => List.mem_flatMap.mpr ⟨_,root,List.mem_flatMap.mpr ⟨_,item,m⟩⟩)

variable [DecidableEq V]

def slices (P : Rules V) (X : List V) (prev : Solver V) (k q N M : Nat) :=
  X.flatMap fun o => levels P X (P.space.d o) prev k q N M X.length none

theorem slices_safe (h : Safe P prev) : Sound P X (slices P X prev k q N M) := by
  intro z m
  obtain ⟨o,_,u⟩ := List.mem_flatMap.mp m
  have t := levels_safe (X:=X) (height:=P.space.d o) (k:=k) (q:=q) (N:=N) (M:=M)
    h X.length none
  rw [block_full] at t;exact t _ u

abbrev Pass (V : Type) := Nat → Solver V
def incoming (P : Rules V) (q N M : Nat) (z : Pass V) : Pass V :=
  fun k X => slices P X (z (k+2*q)) k q N M

def generate (P : Rules V) (N M : Nat) (incoming : Pass V) : Pass V
  | 0 => fun X => table P X 0 N M (seedRows P X 0 M)
  | k+1 => fun X =>
    table P X (k+1) N M (seedRows P X (k+1) M ++ gapPlans P X (generate P N M incoming k) (k+1)
      ++ incoming (k+1) X)

def emptyPass (V : Type) : Pass V := fun _ _ => []
def solve (P : Rules V) (q N M : Nat) : Nat → Pass V
  | 0 => generate P N M (emptyPass V)
  | j+1 => generate P N M (incoming P q N M (solve P q N M j))

def SoundPass (P : Rules V) (b : Pass V) := ∀ k, Safe P (b k)
omit [DecidableEq V] in
theorem Sound.append {l u : List (Plan V)} (a : Sound P X l) (b : Sound P X u) :
    Sound P X (l++u) := by
  intro t m;exact (List.mem_append.mp m).elim (a t) (b t)

theorem generate_safe {extra : Pass V} (ok : SoundPass P extra) (N M : Nat) :
    SoundPass P (generate P N M extra) := by
  intro k
  induction k with
  | zero =>
    intro X;rw [generate];exact safe_table (seed_good _ _ _ _)
  | succ k ih =>
    intro X;rw [generate]
    exact safe_table (((seed_good _ _ _ _).append (gap_safe ih)).append (ok _ X))

theorem incoming_safe {old : Pass V} (v : SoundPass P old) :
    SoundPass P (incoming P q N M old) := fun _ _ => slices_safe (v _)

theorem solve_safe (P : Rules V) (q N M j : Nat) : SoundPass P (solve P q N M j) := by
  induction j with
  | zero => rw [solve];exact generate_safe (by intro k X t m;contradiction) _ _
  | succ j ih => rw [solve];exact generate_safe (incoming_safe ih) _ _

end OnlineRTSP.Route
