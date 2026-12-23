import Candidate.SparseSolver
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}

variable [DecidableEq V] {N M j : Nat} {spec : Accuracy} {extra : Pass V}

def GoodSlices (P : Rules V) (S : List V) (spec : Accuracy) (j N : Nat) (extra : Pass V) :=
  ∀ {i : Nat}, j=i+1 →
    ∀ {X}, X ⊆ S → X.Nodup → ∀ {k w r}, Legal P X (w,r) →
    w.length ≤ k → slots X (w,r) ≤ N →
    ∀ {o}, o ∈ X → ∀ {cuts}, cuts.length ≤ X.length → OrderedCuts (P.space.d o) X w spec.q cuts →
    Simulates P X (w,r) (spec.factor i*remaining P.space (P.space.d o) cuts w) (extra k X)

theorem inherited (light : Geo.Light d X β) (h : Y ⊆ X) : Geo.Light d Y β :=
  fun l n m => light l n (fun _ p => h (m p))

theorem generate_hit (base : Geo.Light P.space X spec.K) (grid : 0<P.grid)
    (limit : Limited P X M) (ok : SoundPass P extra) (valid : GoodSlices P X spec j N extra)
    (k : Nat) : Supports P X k N (spec.factor j) (generate P N M extra k) := by
  induction k with
  | zero =>
    intro Y inc nd p law size cap
    have empty : Y=[] := by
      cases q : Y with
      | nil => rfl
      | cons v l =>
        have m := law.route.nonempty (x:=v) (q.symm ▸ List.mem_cons_self)
        omega
    have cost : 2*spec.K*Geo.diameter P.space Y ≤ spec.factor j * work P.space p.1 := by
      have z : Geo.diameter P.space Y=0 := by rw [empty];rfl
      rw [z,Rat.mul_zero];exact Rat.mul_nonneg (spec.bound _) (work_nn ..)
    rw [generate]
    exact ((seed_hit nd (inherited base inc) spec.nonneg grid (limit.sub inc) law size).change cost).store
      (seed_good _ _ _ _) (limit.sub inc) cap size
  | succ k ih =>
    intro Y inc nd p law size cap
    rcases p with ⟨w,r⟩
    change w.length ≤ _ at size
    have localRows := generate_safe ok N M k
    have allRows := ((seed_good P Y (k+1) M).append (gap_safe (k:=k+1) localRows)).append (ok (k+1) Y)
    rw [generate]
    apply Simulates.store _ allRows (limit.sub inc) cap size
    cases choose_split spec j law.route with
    | easy cost =>
      have t := (seed_hit nd (inherited base inc) spec.nonneg grid (limit.sub inc) law size).change cost
      exact t.add (fun _ m => List.mem_append_left _ (List.mem_append_left _ m))
    | free o y home item l v hit =>
      have u := gap_hit (ih.subset inc) nd law size cap home item l v hit
      exact u.add (fun _ m => List.mem_append_left _ (List.mem_append_right _ m))
    | gains i eq o root cuts c tree cost =>
      have u := (valid eq inc nd law size cap root c tree).change cost
      exact u.add (fun _ m => List.mem_append_right _ m)

theorem solve_hit (base : Geo.Light P.space X spec.K) (grid : 0<P.grid)
    (limit : Limited P X M) (N j : Nat) :
    ∀ k, Supports P X k N (spec.factor j) (solve P spec.q N M j k) := by
  induction j with
  | zero =>
    rw [solve]
    exact generate_hit base grid limit (by intro k X t m;contradiction)
      (by intro i e;contradiction)
  | succ j ih =>
    rw [solve]
    refine generate_hit base grid limit (incoming_safe (solve_safe _ _ _ _ _)) ?_
    intro i eq Y inc nd k w r law size cap o root cuts b seq
    obtain rfl := Nat.succ.inj eq
    have prev : Supports P Y (k+2*spec.q) N (spec.factor j) (solve P spec.q N M j (k+2*spec.q)) :=
      Supports.subset (ih (k+2*spec.q)) inc
    have m := chain_credit (solve_safe _ _ _ _ _ _) prev (limit.sub inc) nd law size cap seq b
    exact m.add (fun _ p => List.mem_flatMap.mpr ⟨o,root,p⟩)

def book (P : Rules V) (X : List V) (spec : Accuracy) (k N M : Nat) :=
  solve P spec.q N M spec.rounds k X

theorem book_correct (base : Geo.Light P.space X spec.K) (grid : 0<P.grid)
    (limit : Limited P X M) (nd : X.Nodup) (k N : Nat) :
    Sound P X (book P X spec k N M) ∧
      ∀ {p : Plan V}, Legal P X p → p.1.length ≤ k → slots X p ≤ N →
      Simulates P X p (spec.eps*work P.space p.1) (book P X spec k N M) := by
  refine ⟨solve_safe _ _ _ _ _ _ _,?_⟩
  intro p h r pos
  have q := solve_hit base grid limit N spec.rounds k (fun _ t => t) nd h r pos
  rw [spec.finishes] at q
  exact q

end OnlineRTSP.Route
