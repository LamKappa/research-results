import Tree
namespace UnknownLocations

-- Choose one representative per nondepot site. Every other label is
-- reinserted at a position of zero distance, including labels at the depot.
def locate (x : Job) (r : List Job) :=
  (depot :: r).find? (fun y => decide (dist x y = 0))

def splitSites : List Job → List Job × List Job
  | [] => ([],[])
  | x :: xs =>
    let (r,z) := splitSites xs
    if (locate x r).isSome then (r,x :: z) else (x :: r,z)

def Covers (r z : List Job) :=
  ∀ x ∈ z, ∃ y ∈ depot :: r, dist x y = 0

def Separated (r : List Job) :=
  (depot :: r).Pairwise (fun a b => dist a b ≠ 0)

theorem locate_iff (x : Job) (r : List Job) :
    (locate x r).isSome ↔ ∃ y ∈ depot :: r, dist x y = 0 := by
  simp only [locate,List.find?_isSome,decide_eq_true_eq]

theorem split_ok (B : List Job) :
    let (r,z) := splitSites B
    (z ++ r).Perm B ∧ Separated r ∧ Covers r z := by
  induction B with
  | nil => simp [splitSites,Separated,Covers]
  | cons x xs ih =>
    rw [splitSites]
    cases hl : splitSites xs with
    | mk r z =>
      simp only [hl] at ih
      obtain ⟨pp,sep,cv⟩ := ih
      by_cases h : (locate x r).isSome
      · simp only [h,↓reduceIte,List.cons_append]
        refine ⟨pp.cons _,sep,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with e|e
        · subst j; exact (locate_iff _ _).mp h
        · exact cv j e
      · simp only [h]
        refine ⟨List.perm_middle.trans (pp.cons _),?_,?_⟩
        · have nz := mt (locate_iff x r).mpr h
          obtain ⟨a,b⟩ := List.pairwise_cons.mp sep
          apply List.pairwise_cons.mpr
          constructor
          · intro j hj
            rcases List.mem_cons.mp hj with e|e
            · subst j; rw [symm]; exact fun d => nz ⟨_,by simp,d⟩
            · exact a _ e
          · exact List.pairwise_cons.mpr ⟨fun j hj d => nz ⟨_,by simp [hj],d⟩,b⟩
        · intro j hj
          obtain ⟨y,hy,eq⟩ := cv _ hj
          exact ⟨y,by simp at hy ⊢; grind,eq⟩

def restore (r : List Job) : List Job → List Job
  | [] => r
  | x :: xs => insertAt ((locate x r).getD depot) x (restore r xs)

variable {A B r z l : List Job}
theorem restore_perm (r z : List Job) : (restore r z).Perm (z ++ r) := by
  induction z with
  | nil => exact .refl _
  | cons x xs ih => exact (insert_perm _ _ _).trans (ih.cons x)

theorem restore_cost (M : Calendar A) (sub : z ++ r ⊆ A) (cv : Covers r z) :
    walk depot (restore r z) ≤ walk depot r := by
  induction z with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨hx,s⟩ := List.cons_subset.mp sub
    have recBound := ih s (fun j h => cv _ (List.mem_cons.mpr (.inr h)))
    have hz := (locate_iff x r).mpr (cv x (by simp))
    cases h : locate x r with
    | none => simp [h] at hz
    | some b =>
      have hb : b ∈ depot :: r := List.mem_of_find?_eq_some h
      have eq : dist x b = 0 := by
        have := List.find?_some (show (depot :: r).find? (fun y => decide (dist x y = 0)) =
          some b from h)
        simpa using this
      have p := restore_perm r xs
      have bs : b ∈ depot :: restore r xs :=
        (p.cons depot).mem_iff.mpr (by simp at hb ⊢; grind)
      have est := insert_cost M (p.subset.trans s) bs hx
      rw [restore,h,Option.getD_some]
      grind

-- The solver sees only the square matrix of distinct sites (0 = depot).
-- It gives nondepot indices starting at one. Invalid outputs cannot satisfy Plain.
abbrev Solver := List (List Rat) → List Nat
def matrix (r : List Job) :=
  (depot :: r).map (fun x => (depot :: r).map (dist x))

def readTour (f : Solver) (r : List Job) :=
  (f (matrix r)).map (fun i => ((depot :: r)[i]?).getD depot)

def liftSites (f : Solver) (B : List Job) :=
  let (r,z) := splitSites B
  restore (readTour f r) z

-- Static mathematical contract, expressed on its decoded output. The
-- quantifier is independent of online states, future events and cut times.
def SiteMetric (r : List Job) :=
  Separated r ∧ Nonneg r ∧
    ∀ x ∈ depot :: r, ∀ y ∈ depot :: r, ∀ z ∈ depot :: r, dist x z ≤ dist x y + dist y z

def Plain (ρ : Rat) (f : Solver) :=
  ∀ r, SiteMetric r → (readTour f r).Perm r ∧
    ∀ l, l.Perm r → walk depot (readTour f r) ≤ ρ * walk depot l

variable {f : Solver} {ρ : Rat}
theorem induced (M : Calendar A) (s : r ⊆ A) (d : Separated r) : SiteMetric r := by
  have sub : depot :: r ⊆ depot :: A := by
    intro j hj
    rcases List.mem_cons.mp hj with e|e
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (s e))
  exact ⟨d,fun _ a _ b => M.valid _ (sub a) _ (sub b),
    fun _ a _ b _ c => M.tri _ (sub a) _ (sub b) _ (sub c)⟩

theorem sites (M : Calendar A) (p : 1 ≤ ρ) (fok : Plain ρ f)
    (s : B ⊆ A) (nd : B.Nodup) :
    (liftSites f B).Perm B ∧
      ∀ l, l.Perm B → walk depot (liftSites f B) ≤ ρ * walk depot l := by
  have ok := split_ok B
  unfold liftSites
  cases e : splitSites B with
  | mk r z =>
    simp only [e] at ok
    obtain ⟨perm,sep,cv⟩ := ok
    have rb := (List.subset_append_right z r).trans perm.subset
    have nr := (List.nodup_append.mp (perm.nodup_iff.mpr nd)).2.1
    obtain ⟨fp,fc⟩ := fok r (induced M (rb.trans s) sep)
    have together := (fp.append_left z).trans perm
    refine ⟨(restore_perm _ _).trans together,?_⟩
    intro l lp
    have cv' : Covers (readTour f r) z := by
      intro j hj
      obtain ⟨y,hy,eq⟩ := cv _ hj
      exact ⟨_,(fp.cons depot).mem_iff.mpr hy,eq⟩
    have est := restore_cost M (together.subset.trans s) cv'
    have cost := fc _ (retained_perm nr (rb.trans lp.symm.subset))
    have ds := (shortcut M (retained r l).1 (lp.subset.trans s) (List.mem_cons_self ..)).1
    have := Rat.mul_le_mul_of_nonneg_left ds (show 0 ≤ ρ by grind)
    grind

theorem lift_circle (M : Calendar A) (p : 1 ≤ ρ) (fok : Plain ρ f) :
    Circle ρ (liftSites f) A :=
  ⟨fun _ s nd => (sites M p fok s nd).1, fun _ s nd => (sites M p fok s nd).2⟩

def strategy (ρ : Rat) (f : Solver) := run ρ (guarded (liftSites f))

theorem from_static (p : 1 ≤ ρ) (fok : Plain ρ f) (M : Calendar A) :
    let out := strategy ρ f A
    Executed out.log out.home ∧
    ((records out.log).map Visit.job).Perm A ∧ out.log.length ≤ A.length ∧
    out.home ≤ (1+ρ)*OPT A :=
  transfer M p (lift_circle M p fok)

theorem from_static_causal (p : 1 ≤ ρ) (fok : Plain ρ f)
    (M : Calendar A) (N : Calendar (A ++ B)) (futureRows : ∀ y ∈ B, t < y.time) :
    byTime t (strategy ρ f (A ++ B)).log = byTime t (strategy ρ f A).log :=
  transfer_service M N p (lift_circle M p fok) (lift_circle N p fok) futureRows

#print axioms split_ok
#print axioms restore_cost
#print axioms sites
#print axioms from_static
#print axioms from_static_causal
end UnknownLocations
