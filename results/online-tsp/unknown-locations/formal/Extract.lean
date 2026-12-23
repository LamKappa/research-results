import Projection
namespace UnknownLocations.Reverse

def copies (A : List Job) (idx : List Nat) (leaf : Bool) : List Mark :=
  idx.flatMap fun i => A.map fun a => ⟨i,a,leaf⟩

variable {A : List Job} {idx : List Nat} {i k : Nat} {l L : List Mark} {flag : Bool}

theorem group_eq (i : Nat) (l : List Mark) :
    groupOrder i l = (l.filter (fun a => decide (a.group = i))).map Mark.site := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : a.group = i <;> simp [groupOrder,ih,e]

theorem block (A : List Job) (i j : Nat) (b : Bool) :
    groupOrder i (A.map (fun a => ⟨j,a,b⟩)) = if j = i then A else [] := by
  induction A with
  | nil => simp [groupOrder]
  | cons x xs ih => rw [List.map_cons,groupOrder,ih]; split <;> rfl

theorem projection (A : List Job) (nd : idx.Nodup) (i : Nat) (flag : Bool) :
    groupOrder i (copies A idx flag) = if i ∈ idx then A else [] := by
  induction idx with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨h,d⟩ := List.nodup_cons.mp nd
    have ap : ∀ l r, groupOrder i (l ++ r) = groupOrder i l ++ groupOrder i r := by
      intro l r; simp [group_eq]
    rw [copies,List.flatMap_cons,ap,block]
    change _ ++ groupOrder i (copies A js flag) = _
    rw [ih d]
    by_cases e : j = i
    · subst j; simp [h]
    · simp [e,Ne.symm e]

theorem projected_perm (p : L.Perm (copies A idx flag)) (nd : idx.Nodup)
    (hi : i ∈ idx) : (groupOrder i L).Perm A := by
  have pp := (p.filter (fun a => decide (a.group = i))).map Mark.site
  rw [← group_eq,← group_eq,projection A nd,ite_eq_left hi] at pp
  exact pp

theorem belongs (p : L.Perm (copies A idx flag)) : ∀ a ∈ L, a.site ∈ A := by
  intro a h
  obtain ⟨_,_,h'⟩ := List.mem_flatMap.mp (p.subset h)
  obtain ⟨x,hx,e⟩ := List.mem_map.mp h'
  subst a; exact hx

def pick (d : List Job) : List (List Job) → List Job
  | [] => d
  | x :: l =>
    let y := pick d l
    if walk depot x ≤ walk depot y then x else y

theorem pick_spec (d : List Job) (l : List (List Job)) :
    pick d l ∈ d :: l ∧ ∀ x ∈ d :: l, walk depot (pick d l) ≤ walk depot x := by
  induction l with
  | nil => simp [pick]
  | cons x l ih =>
    rw [pick]
    by_cases e : walk depot x ≤ walk depot (pick d l)
    · simp only [e,↓reduceIte]
      refine ⟨by simp,?_⟩
      intro y hy
      by_cases eq : y = x
      · subst y; exact Rat.le_refl
      · exact Rat.le_trans e (ih.2 y (by simp at hy ⊢; grind))
    · simp only [e,↓reduceIte]
      refine ⟨by have := ih.1; simp at this ⊢; grind,?_⟩
      intro y hy
      by_cases eq : y = x
      · subst y; grind
      · exact ih.2 y (by simp at hy ⊢; grind)

-- None is the no-second-batch trial. The table indexes only simulations.
abbrev Trial := Option (Nat × Nat)
def tests (k : Nat) : List Trial :=
  none :: (List.range (2*k)).flatMap (fun a =>
    (List.range (k-1)).map (fun q => some (a+1,q+1)))

theorem mem_tests {a q : Nat} (ha : 1 ≤ a) (a' : a ≤ 2*k)
    (hq : 1 ≤ q) (q' : q < k) : some (a,q) ∈ tests k :=
  List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨a-1,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨q-1,List.mem_range.mpr (by omega),by simp; omega⟩⟩))

def pool (k : Nat) (log : Trial → List Mark) :=
  (tests k).flatMap fun z => (List.range k).map (fun i => groupOrder i (log z))

def extract (A : List Job) (k : Nat) (log : Trial → List Mark) := pick A (pool k log)

variable {log : Trial → List Mark}
def AllOld (A : List Job) (k : Nat) (log : Trial → List Mark) :=
  ∀ z ∈ tests k, (log z).Perm (copies A (List.range k) false)

theorem extract_perm (cov : AllOld A k log) : (extract A k log).Perm A := by
  have mem := (pick_spec A (pool k log)).1
  rcases List.mem_cons.mp mem with eq|m
  · rw [extract,eq]
  · obtain ⟨z,hz,hh⟩ := List.mem_flatMap.mp m
    obtain ⟨j,hj,e⟩ := List.mem_map.mp hh
    rw [extract,← e]
    exact projected_perm (cov z hz) List.nodup_range hj

theorem extract_best (A : List Job) {z : Trial} (hz : z ∈ tests k) (log : Trial → List Mark) :
    (k:Rat)*walk depot (extract A k log) ≤
    total (List.range k) (fun i => walk depot (groupOrder i (log z))) := by
  have h : ∀ i ∈ List.range k,
      walk depot (extract A k log) ≤ walk depot (groupOrder i (log z)) :=
    fun i hi => (pick_spec _ _).2 _ (List.mem_cons.mpr (.inr
      (List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨i,hi,rfl⟩⟩)))
  have w := total_mono (f:=fun _ => walk depot (extract A k log))
    (g:=fun i => walk depot (groupOrder i (log z))) h
  rwa [total_const,List.length_range] at w

def lateGroup (q i : Nat) := decide (q ≤ i)
theorem suffix_length (k q : Nat) :
    ((List.range k).filter (lateGroup q)).length = k-q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases e : q ≤ k <;> simp [lateGroup,e] <;> omega

variable {W H s β δ η : Rat}

theorem only_old (M : Calendar A) (nd : idx.Nodup) (pos : 0 ≤ δ)
    (cov : L.Perm (copies A idx false)) :
    total idx (fun i => walk depot (groupOrder i L)) ≤ travel δ root L := by
  have sub := belongs cov
  have d : ∀ a ∈ root :: L, a.site ∈ depot :: A := by
    intro a ha
    rcases List.mem_cons.mp ha with e|e
    · subst a; simp [root]
    · exact List.mem_cons.mpr (.inr (sub a e))
  have c := total_travel nd pos M d
  simp only [proj_root] at c
  exact Rat.le_trans (total_mono (fun i _ => (unpad M sub i).2 depot (by simp))) c

-- The policy-to-table bridge is deliberately outside this lemma: these
-- hypotheses must eventually be derived from the simulated policy.
theorem table_result (M : Calendar A) (opt : bestOrder.Perm A)
    (price : walk depot bestOrder = H) (minimal : ∀ l, l.Perm A → H ≤ walk depot l)
    (lo : W ≤ H) (hi : H ≤ 2*W) (hs : 0 ≤ s) (pos : 0 ≤ δ)
    (hk : 0 < k) (hb : 1 ≤ β) (slack : β+4 ≤ k*η)
    (cov : AllOld A k log)
    (alone : s+travel δ root (log none) ≤ β*(k*H)+H)
    (joint : ∀ a q : Nat, some (a,q) ∈ tests k → s < a*W → a*W ≤ q*H →
      ∃ R, R.Perm (copies A ((List.range k).filter (lateGroup q)) true) ∧
       s+travel δ root (log (some (a,q)) ++ R) ≤ β*(k*H+H)+H) :
    (extract A k log).Perm A ∧
    walk depot (extract A k log) ≤ (β-1+η)*H := by
  refine ⟨extract_perm cov,?_⟩
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hk)
  by_cases early : s < ((k:Rat)-2)*H
  · obtain ⟨a,q,h1,h2,h3,h4,ha,hu,hq⟩ := witness k hs lo hi early
    have member := mem_tests h1 h2 h3 h4
    obtain ⟨R,rp,bd⟩ := joint _ _ member ha hu
    have lp := cov _ member
    have all : ∀ j ∈ log (some (a,q)) ++ R, j.site ∈ A := by
      intro j hj
      rcases List.mem_append.mp hj with h|h
      · exact belongs lp _ h
      · exact belongs rp _ h
    have cards : (((List.range k).filter (lateGroup q)).length:Rat) =
        ((List.range k).length:Rat) - (q:Rat) := by
      rw [suffix_length,List.length_range]
      have e : (k-q:Nat)+q=k := by omega
      have := congrArg Nat.cast (α:=Nat) (β:=Rat) e
      rw [Rat.natCast_add] at this
      grind
    have right : ∀ i ∈ List.range k, lateGroup q i → (groupOrder i R).Perm A :=
      fun _ hi yes => projected_perm rp (List.nodup_range.filter _) (List.mem_filter.mpr ⟨hi,yes⟩)
    have sum := extraction_bill List.nodup_range pos M all opt price minimal
      (lateGroup q) right cards hq (β:=β) (η:=η)
      (by simpa using bd) (by simpa using slack)
    rw [List.length_range] at sum
    exact Rat.le_trans (extract_best A member log) sum
  · have entry : none ∈ tests k := List.mem_cons_self ..
    have est := Rat.le_trans (extract_best A entry log)
      (only_old M List.nodup_range pos (cov _ entry))
    have nn : 0 ≤ H := price ▸ walk_nn M (List.mem_cons_self ..) opt.subset
    have coeff : 3 ≤ (k:Rat)*η := by grind
    have mult := Rat.mul_le_mul_of_nonneg_right coeff nn
    grind

theorem tests_length (k : Nat) : (tests k).length = 1 + (2*k)*(k-1) := by
  have calcLen (l : List Nat) :
      (l.flatMap (fun a => (List.range (k-1)).map (fun q => some (a+1,q+1)))).length =
      l.length * (k-1) := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons,List.length_append,List.length_map,
                        List.length_range,ih,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
  unfold tests
  rw [List.length_cons,calcLen,List.length_range]; omega

#print axioms extract_perm
#print axioms extract_best
#print axioms table_result
#print axioms tests_length
end UnknownLocations.Reverse
