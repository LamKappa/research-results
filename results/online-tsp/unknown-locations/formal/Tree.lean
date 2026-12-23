import Physical
namespace UnknownLocations

theorem symm (x y : Job) : dist x y = dist y x := by
  unfold dist
  split <;> split <;> grind

variable {A B l m : List Job} {x y : Job}

theorem bypass (M : Calendar A) (hx : x ∈ depot :: A) (hy : y ∈ depot :: A)
    (sub : l ⊆ A) : walk x l ≤ dist x y + walk y l := by
  cases l with
  | nil => exact M.tri _ hx _ hy depot (by simp)
  | cons z l =>
    have := M.tri _ hx _ hy z (List.mem_cons.mpr (.inr (List.cons_subset.mp sub).1))
    simp only [walk]
    grind

theorem shortcut (M : Calendar A) (sl : m.Sublist l) (sub : l ⊆ A)
    (hx : x ∈ depot :: A) : walk x m ≤ walk x l ∧ tailCost m ≤ tailCost l := by
  induction sl generalizing x with
  | slnil => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | @cons a b y sl ih =>
    obtain ⟨hy,hb⟩ := List.cons_subset.mp sub
    have hey : y ∈ depot :: A := List.mem_cons.mpr (.inr hy)
    have w := (ih hb hey).1
    have hw := bypass M hx hey (sl.subset.trans hb)
    rw [walk,tailCost]
    constructor
    · grind
    · cases a with
      | nil =>
        change 0 ≤ walk y b
        have := M.valid y hey depot (by simp)
        change dist y depot ≤ walk y b at w
        grind
      | cons j js =>
        have := M.valid _ hey j (List.mem_cons.mpr (.inr
          (List.cons_subset.mp (sl.subset.trans hb)).1))
        rw [walk] at w
        rw [tailCost]
        grind
  | @cons_cons a b y sl ih =>
    obtain ⟨hy,hb⟩ := List.cons_subset.mp sub
    have w := (ih hb (List.mem_cons.mpr (.inr hy))).1
    simp only [walk,tailCost]
    grind

-- Keep a single occurrence of every required label; this is also used on
-- comparison paths, which may have extra vertices and no initial depot leg.
def retain (B : List Job) : List Job → List Job
  | [] => []
  | j :: js => if j ∈ B ∧ j ∉ js then j :: retain B js else retain B js

theorem retained (B l : List Job) :
    (retain B l).Sublist l ∧ (retain B l).Nodup ∧
    ∀ j, j ∈ retain B l ↔ j ∈ B ∧ j ∈ l := by
  induction l with
  | nil => simp [retain]
  | cons x l ih =>
    obtain ⟨sl,nd,mem⟩ := ih
    rw [retain]
    split
    · next h =>
      exact ⟨sl.cons_cons _,List.nodup_cons.mpr ⟨fun a => h.2 (sl.subset a),nd⟩,
        by intro j; simp only [List.mem_cons,mem]; grind⟩
    · exact ⟨sl.cons _,nd,by intro j; simp only [List.mem_cons,mem]; grind⟩

theorem retained_perm (nd : B.Nodup) (sub : B ⊆ l) : (retain B l).Perm B := by
  obtain ⟨_,h,e⟩ := retained B l
  exact (List.perm_ext_iff_of_nodup h nd).mpr
    (fun j => (e j).trans ⟨fun t => t.1,fun hj => ⟨hj,sub hj⟩⟩)

abbrev Edge := Job × Job
def weight (e : Edge) := dist e.1 e.2
def bill : List Edge → Rat
  | [] => 0
  | e :: es => weight e + bill es

variable {E : List Edge}
def Adj (E : List Edge) (a b : Job) := (a,b) ∈ E ∨ (b,a) ∈ E

-- Every nonempty cut of unvisited jobs can reach a different side.
def Connects (B l : List Job) (E : List Edge) : Prop :=
  ∀ U : Job → Prop, (∀ a, U a → a ∈ l) → (∃ a, U a) →
    ∃ a b, U a ∧ ¬ U b ∧ b ∈ B ∧ Adj E a b

def edges (x : Job) : List Job → List Edge
  | [] => [(x,depot)]
  | y :: ys => (x,y) :: edges y ys

theorem bill_edges (x : Job) (l : List Job) : bill (edges x l) = walk x l := by
  induction l generalizing x <;> simp_all [edges,walk,bill,weight,Rat.add_zero]

theorem leaves_path (U : Job → Prop) (h : ¬ U depot)
    (a : ∃ j ∈ x :: l, U j) :
    ∃ i j, U i ∧ ¬ U j ∧ j ∈ depot :: x :: l ∧ (i,j) ∈ edges x l := by
  induction l generalizing x with
  | nil =>
    have hx : U x := by simpa using a
    exact ⟨x,depot,hx,h,by simp,by simp [edges]⟩
  | cons y l ih =>
    by_cases b : ∃ j ∈ y :: l, U j
    · obtain ⟨i,j,p,q,r,s⟩ := ih b
      exact ⟨i,j,p,q,by simp at r ⊢; grind,List.mem_cons.mpr (.inr s)⟩
    · have p : U x := by
        obtain ⟨j,m,u⟩ := a
        rcases List.mem_cons.mp m with e|e
        · exact e ▸ u
        · exact False.elim (b ⟨_,e,u⟩)
      exact ⟨x,y,p,fun u => b ⟨y,by simp,u⟩,by simp,by simp [edges]⟩
theorem bill_erase {e : Edge} (he : e ∈ E) :
    bill E = weight e + bill (E.erase e) := by
  induction E with
  | nil => simp at he
  | cons f l ih =>
    by_cases h : f = e
    · subst f; rw [List.erase_cons_head, bill]
    · rw [List.erase_cons_tail (by simpa using h),bill,bill]
      have := ih ((List.mem_cons.mp he).resolve_left (Ne.symm h))
      grind

def Sealed (l : List Job) (E : List Edge) (U : Job → Prop) :=
  ∀ a b, a ∈ l → b ∈ l → Adj E a b → U a → U b

-- The internal component of x in the comparison graph is defined
-- extensionally. Charge one edge from this component to a visited vertex.
def Component (l : List Job) (E : List Edge) (x a : Job) :=
  a ∈ l ∧ ∀ U, Sealed l E U → U x → U a

theorem pay (ub : l ⊆ B) (con : Connects B l E) (hx : x ∈ l) (nd : l.Nodup) :
    ∃ e ∈ E, (∃ a ∈ l, ∃ b ∈ B, b ∉ l ∧ weight e = dist a b) ∧
        Connects B (l.erase x) (E.erase e) := by
  let R := Component l E x
  have rx : R x := ⟨hx,fun _ _ p => p⟩
  obtain ⟨a,b,ra,nb,bb,ab⟩ := con R (fun _ h => h.1) ⟨x,rx⟩
  have gone : b ∉ l := by
    intro hb
    exact nb ⟨hb,fun _ cl q => cl _ _ ra.1 hb ab (ra.2 _ cl q)⟩
  have edge : ∃ e ∈ E, (e = (a,b) ∨ e = (b,a)) ∧ weight e = dist a b := by
    rcases ab with he|he
    · exact ⟨_,he,.inl rfl,rfl⟩
    · exact ⟨_,he,.inr rfl,symm _ _⟩
  obtain ⟨e,he,orient,wt⟩ := edge
  refine ⟨e,he,⟨a,ra.1,b,bb,gone,wt⟩,?_⟩
  intro U inside live
  have inL : ∀ j, U j → j ∈ l := fun _ h => List.mem_of_mem_erase (inside _ h)
  have nx : ¬U x := fun ux => nd.not_mem_erase (inside _ ux)
  have keep : ∀ i j, U i → ¬U j → j ∈ l ∨ ¬U a → Adj E i j →
      Adj (E.erase e) i j := by
    intro i j ui nj cancel hij
    have hi := inL i ui
    have neq : (i,j) ≠ e ∧ (j,i) ≠ e := by grind
    unfold Adj at *
    rwa [List.mem_erase_of_ne neq.1,List.mem_erase_of_ne neq.2]
  by_cases cl : Sealed l E (fun j => ¬U j)
  · have na := ra.2 _ cl nx
    obtain ⟨i,j,ui,nj,jb,ij⟩ := con U inL live
    exact ⟨i,j,ui,nj,jb,keep _ _ ui nj (.inr na) ij⟩
  · classical
    have hit : ∃ i j, i ∈ l ∧ j ∈ l ∧ Adj E i j ∧ ¬U i ∧ U j := by
      apply Classical.byContradiction
      intro no
      apply cl
      exact fun i j hi hj ij ni uj => no ⟨i,j,hi,hj,ij,ni,uj⟩
    obtain ⟨i,j,hi,hj,ij,ni,uj⟩ := hit
    have ji : Adj E j i := Or.symm ij
    have ib : i ∈ B := by
      -- The current universe also contains every unvisited point.
      exact ub hi
    exact ⟨j,i,uj,ni,ib,keep _ _ uj ni (.inl hi) ji⟩

-- The visited permutation itself supplies a concrete insertion position.
def splice (anchor x : Job) : List Job → List Job
  | [] => [x]
  | a :: as => if a = anchor then a :: x :: as else a :: splice anchor x as

theorem splice_perm (a x : Job) (l : List Job) : (splice a x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    rw [splice]
    split
    · exact List.Perm.swap _ _ _
    · exact (ih.cons y).trans (List.Perm.swap _ _ _)

theorem splice_cost {a start : Job} (M : Calendar A) (sub : l ⊆ A)
    (mem : a ∈ l) (hx : x ∈ A) :
    walk start (splice a x l) ≤ walk start l + 2*dist x a := by
  induction l generalizing start with
  | nil => simp at mem
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.cons_subset.mp sub
    rw [splice]
    split
    · next he =>
      subst y
      have := bypass M (List.mem_cons.mpr (.inr hx)) (List.mem_cons.mpr (.inr hy)) hl
      rw [walk,walk,walk,symm a x]
      grind
    · next ne =>
      have w := ih (start:=y) hl ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))
      rw [walk,walk]
      grind

def insertAt (b x : Job) (v : List Job) :=
  if b = depot then x :: v else splice b x v

theorem insert_perm (b x : Job) (v : List Job) :
    (insertAt b x v).Perm (x :: v) := by
  unfold insertAt
  split
  · exact List.Perm.refl _
  · exact splice_perm _ _ _

theorem insert_cost (M : Calendar A) (sub : l ⊆ A) (mem : y ∈ depot :: l)
    (hx : x ∈ A) :
    walk depot (insertAt y x l) ≤ walk depot l + 2*dist x y := by
  unfold insertAt
  split
  · next he =>
    subst y
    have := bypass M (List.mem_cons.mpr (.inr hx)) (List.mem_cons_self ..) sub
    rw [walk,symm depot x]
    grind
  · next ne => exact splice_cost M sub ((List.mem_cons.mp mem).resolve_left ne) hx

def choices (v l : List Job) :=
  l.flatMap (fun x => (depot :: v).map (fun b => (x,b)))

def best : List Edge → Option Edge
  | [] => none
  | e :: es => match best es with
    | none => some e
    | some f => if weight e ≤ weight f then some e else some f

theorem best_ok (L : List Edge) (h : L ≠ []) :
    ∃ e, best L = some e ∧ e ∈ L ∧ ∀ j ∈ L, weight e ≤ weight j := by
  induction L with
  | nil => contradiction
  | cons e l ih =>
    by_cases b : l = []
    · subst l
      exact ⟨e,rfl,by simp,by simp⟩
    obtain ⟨f,hf,fl,le⟩ := ih b
    rw [best,hf]
    by_cases w : weight e ≤ weight f
    · refine ⟨e,by simp [w],by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|j'
      · exact Rat.le_refl
      · exact Rat.le_trans w (le _ j')
    · refine ⟨f,by simp [w],by simp [fl],?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|j'
      · grind
      · exact le _ j'

theorem choices_mem {a b : Job} : (a,b) ∈ choices l m ↔ a ∈ m ∧ b ∈ depot :: l := by
  simp [choices]; grind

def grow : Nat → List Job → List Job → List Job
  | 0, v, _ => v
  | t+1, v, todo =>
    match best (choices v todo) with
    | none => v
    | some (x,b) => grow t (insertAt b x v) (todo.erase x)

theorem bill_nonneg (D : Nonneg A) (src : ∀ e ∈ E, e.1 ∈ depot :: A ∧ e.2 ∈ depot :: A) :
    0 ≤ bill E := by
  induction E with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    have h := src e (by simp)
    have hw : 0 ≤ weight e := D _ h.1 _ h.2
    have := ih (fun j hj => src j (by simp [hj]))
    rw [bill]; grind
-- Each insertion costs at most twice its own crossing edge. The proof
-- removes a distinct comparison edge, without needing the optimum order.
theorem grow_bound (M : Calendar A) (v l : List Job) (E : List Edge) (fuel : Nat)
    (len : l.length ≤ fuel) (nd : l.Nodup) (sub : v ++ l ⊆ A)
    (src : ∀ e ∈ E, e.1 ∈ depot :: A ∧ e.2 ∈ depot :: A)
    (con : Connects (depot :: (v ++ l)) l E) :
    (grow fuel v l).Perm (v ++ l) ∧
    walk depot (grow fuel v l) ≤ walk depot v + 2*bill E := by
  induction fuel generalizing v l E with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    have := bill_nonneg M.valid src
    simp only [grow,List.append_nil]
    exact ⟨.refl _,by grind⟩
  | succ k ih =>
    by_cases h : l = []
    · subst l
      have := bill_nonneg M.valid src
      rw [List.append_nil]
      exact ⟨.refl _,by grind [grow,choices,best]⟩
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ h
    have ch : (z,depot) ∈ choices v l := choices_mem.mpr ⟨hz,by simp⟩
    obtain ⟨⟨x,b⟩,choose,mem,small⟩ := best_ok (choices v l) (by intro e; simp [e] at ch)
    obtain ⟨hx,hb⟩ := choices_mem.mp mem
    obtain ⟨e,he,⟨a,ha,c,hc,nc,we⟩,nextCon⟩ :=
      pay (List.subset_cons_of_subset _ (List.subset_append_right v l)) con hx nd
    have cv : c ∈ depot :: v := by simpa [nc] using hc
    have cmp : dist x b ≤ dist a c := small _ (choices_mem.mpr ⟨ha,cv⟩)
    have wt := bill_erase he
    have ins := insert_cost M (List.append_subset.mp sub).1 hb ((List.append_subset.mp sub).2 hx)
    have same : (insertAt b x v ++ l.erase x).Perm (v ++ l) := by
      apply ((insert_perm b x v).append_right (l.erase x)).trans
      rw [List.cons_append]
      exact List.perm_middle.symm.trans ((List.perm_cons_erase hx).symm.append_left v)
    have len' : (l.erase x).length ≤ k := by rw [List.length_erase_of_mem hx]; omega
    have co : Connects (depot :: (insertAt b x v ++ l.erase x)) (l.erase x) (E.erase e) := by
      intro U si live
      obtain ⟨a',b',ua,nb,bb,adj⟩ := nextCon U si live
      exact ⟨a',b',ua,nb,(same.cons depot).mem_iff.mpr bb,adj⟩
    have src' := fun j (hj : j ∈ E.erase e) => src j (List.mem_of_mem_erase hj)
    obtain ⟨perm,bound⟩ := ih _ _ _ len' (nd.erase x) (same.subset.trans sub) src' co
    rw [grow,choose]
    exact ⟨perm.trans same,by grind⟩

def fallback (B : List Job) := grow B.length [] B

theorem edge_src (sub : x :: l ⊆ A) :
    ∀ e ∈ edges x l, e.1 ∈ depot :: A ∧ e.2 ∈ depot :: A := by
  induction l generalizing x with
  | nil =>
    have hx := (List.cons_subset.mp sub).1
    simp [edges,hx]
  | cons y l ih =>
    obtain ⟨hx,sub'⟩ := List.cons_subset.mp sub
    have hy := (List.cons_subset.mp sub').1
    intro e he
    rw [edges] at he
    rcases List.mem_cons.mp he with rfl|h
    · simp [hx,hy]
    · exact ih sub' _ h

theorem onPath (M : Calendar A) (sb : B ⊆ A) (nd : B.Nodup) (perm : l.Perm B) :
    (fallback B).Perm B ∧ walk depot (fallback B) ≤ 2*tailCost l := by
  cases l with
  | nil =>
    have : B = [] := List.length_eq_zero_iff.mp perm.length_eq.symm
    subst B
    exact ⟨.refl _,by simp [fallback,walk,grow,tailCost,dist]⟩
  | cons x l =>
    have no : depot ∉ B := by
      intro h
      have := (M.rows.item (sb h)).1
      simp [depot] at this
    have co : Connects (depot :: ([] ++ B)) B (edges x l) := by
      intro U su live
      have nn : ¬U depot := fun d => no (su _ d)
      obtain ⟨j,hj⟩ := live
      obtain ⟨a,b,ua,nb,mb,ab⟩ := leaves_path (x:=x) (l:=l) U nn
        ⟨j,perm.mem_iff.mpr (su _ hj),hj⟩
      exact ⟨a,b,ua,nb,(perm.cons depot).mem_iff.mp mb,.inl ab⟩
    obtain ⟨p,q⟩ := grow_bound M [] B _ B.length (by omega) nd sb
      (edge_src (perm.subset.trans sb)) co
    rw [bill_edges,walk] at q
    refine ⟨p,?_⟩
    have eq : dist depot depot = 0 := by simp [dist]
    unfold fallback
    rw [tailCost]
    grind

theorem backup (M : Calendar A) (sb : B ⊆ A) (nd : B.Nodup)
    (sl : l ⊆ A) (bl : B ⊆ l) :
    (fallback B).Perm B ∧ walk depot (fallback B) ≤ 2*tailCost l := by
  obtain ⟨p,w⟩ := onPath M sb nd (retained_perm nd bl)
  have short := (shortcut M (retained B l).1 sl (List.mem_cons_self ..)).2
  exact ⟨p,by grind⟩

-- Only an ordinary closed tour guarantee is required of F.
structure Circle (r : Rat) (F : Planner) (A : List Job) : Prop where
  perm : ∀ B ⊆ A, B.Nodup → (F B).Perm B
  bound : ∀ B ⊆ A, B.Nodup → ∀ l, l.Perm B → walk depot (F B) ≤ r * walk depot l

def guarded (F : Planner) (B : List Job) : List Job :=
  let c := F B
  let d := fallback B
  if walk depot c ≤ walk depot d then c else d

variable {r : Rat} {F : Planner}
theorem guard_spec (M : Calendar A) (p : 1 ≤ r) (f : Circle r F A) :
    Static r (guarded F) A := by
  constructor
  · intro B sb nd
    have pm := f.perm B sb nd
    have pf := (onPath M sb nd (.refl B)).1
    simp only [guarded]
    split <;> assumption
  · intro B sb nd l sl bl
    have h := f.bound B sb nd _ (retained_perm nd bl)
    have est := (shortcut M (retained B l).1 sl (List.mem_cons_self ..)).1
    have hmul := Rat.mul_le_mul_of_nonneg_left est (show 0 ≤ r by grind)
    simp only [guarded]
    split <;> grind
  · intro B sb nd l sl bl
    have := (backup M sb nd sl bl).2
    simp only [guarded]
    split <;> grind

theorem transfer (M : Calendar A) (p : 1 ≤ r) (f : Circle r F A) :
    let out := run r (guarded F) A
    Executed out.log out.home ∧
    ((records out.log).map Visit.job).Perm A ∧ out.log.length ≤ A.length ∧
    out.home ≤ (1+r)*OPT A :=
  closed M p (guard_spec M p f)

theorem transfer_service (M : Calendar A) (M' : Calendar (A ++ B))
    (p : 1 ≤ r) (f : Circle r F A) (f' : Circle r F (A ++ B))
    (h : ∀ y ∈ B, t < y.time) :
    byTime t (run r (guarded F) (A ++ B)).log = byTime t (run r (guarded F) A).log :=
  service_causal M M' p (guard_spec M p f) (guard_spec M' p f') h

theorem fallback_two (M : Calendar A) : Static 2 fallback A := by
  constructor
  · exact fun B s n => (onPath M s n (.refl B)).1
  · intro B sb nd l sl bl
    have h := (backup M sb nd sl bl).2
    cases l with
    | nil =>
      simp only [walk,tailCost] at *
      have := M.valid depot (by simp) depot (by simp)
      grind
    | cons x l =>
      have dx := M.valid depot (by simp) x
        (List.mem_cons.mpr (.inr (List.cons_subset.mp sl).1))
      rw [tailCost] at h
      rw [walk]
      grind
  · exact fun _ sb nd _ sl bl => (backup M sb nd sl bl).2

theorem tree_run (M : Calendar A) :
    let out := run 2 fallback A
    Executed out.log out.home ∧
    ((records out.log).map Visit.job).Perm A ∧ out.log.length ≤ A.length ∧
    out.home ≤ 3*OPT A := by
  have h := closed M (by grind) (fallback_two M)
  simpa only [show (1:Rat)+2=3 by grind] using h

theorem guarded_five_halves (M : Calendar A) (f : Circle (3/2) F A) :
    let out := run (3/2) (guarded F) A
    Executed out.log out.home ∧
    ((records out.log).map Visit.job).Perm A ∧ out.log.length ≤ A.length ∧
    2*out.home ≤ 5*OPT A := by
  obtain ⟨a,b,c,d⟩ := transfer M (by grind) f
  exact ⟨a,b,c,by grind⟩

#eval (run 2 fallback sample).log.map (fun f => (f.start, f.order.map Job.id, f.finish))
#print axioms pay
#print axioms grow_bound
#print axioms backup
#print axioms guard_spec
#print axioms transfer
#print axioms transfer_service
#print axioms tree_run
#print axioms guarded_five_halves
end UnknownLocations
