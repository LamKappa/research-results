import Candidate.Locations

namespace OnlineRTSP
variable {n : Nat}

def winner (d : Data n) (r : Calendar n) (j : Fin (size d)) : Fin n :=
  cheapest (fun i => -(r i)) (centre d j) (cluster d (some j))
def grouped (d : Data n) (r : Calendar n) : Calendar (size d) :=
  fun j => r (winner d r j)

theorem winner_in (d : Data n) (r : Calendar n) (j : Fin (size d)) :
    locate d (winner d r j) = some j := by
  have h : winner d r j ∈ centre d j :: cluster d (some j) := cheapest_mem _ _ _
  rcases List.mem_cons.mp h with e|h
  · rw [e,locate_centre]
  · exact (mem_cluster ..).mp h

theorem winner_ge (d : Data n) (r : Calendar n) {j : Fin (size d)} {i : Fin n}
    (hi : locate d i = some j) : r i ≤ grouped d r j := by
  have l := cheapest_le (fun i => -(r i)) (centre d j) (cluster d (some j))
    (z:=i) (List.mem_cons.mpr (.inr ((mem_cluster ..).mpr hi)))
  change - (grouped d r j) ≤ - (r i) at l
  grind

theorem grouped_nonnegative (d : Data n) {r : Calendar n} (v : Valid r) :
    Valid (grouped d r) := fun j => v (winner d r j)

theorem SameUntil.flip {r s : Calendar n} {t} (h : SameUntil r s t) : SameUntil s r t :=
  fun i => (h i).symm

theorem grouped_le_of_seen (d : Data n) {r s : Calendar n} {t} (h : SameUntil r s t)
    {j : Fin (size d)} (le : grouped d r j ≤ t) : grouped d s j ≤ grouped d r j := by
  have x := winner_ge d r (winner_in d s j)
  have y := h.value (Rat.le_trans x le)
  change s (winner d s j) ≤ grouped d r j
  rw [←y];exact x

theorem grouped_history (d : Data n) {r s : Calendar n} {t}
    (h : SameUntil r s t) : SameUntil (grouped d r) (grouped d s) t := by
  intro j
  unfold Released
  have h₁ := grouped_le_of_seen d h (j:=j)
  have h₂ := grouped_le_of_seen d h.flip (j:=j)
  grind

def latest (r : Calendar n) : List (Fin n) → Rat
  | [] => 0
  | i::is => max (r i) (latest r is)

theorem latest_le (r : Calendar n) (l : List (Fin n)) (t : Rat) :
    latest r l ≤ t ↔ 0 ≤ t ∧ ∀ i ∈ l, r i ≤ t := by
  induction l with
  | nil => simp [latest]
  | cons i is ih =>
    rw [latest]
    simp only [List.mem_cons]
    grind

theorem latest_nonneg (r : Calendar n) (l : List (Fin n)) :
    0 ≤ latest r l := ((latest_le ..).mp (by grind : latest r l ≤ latest r l)).1

theorem latest_ge (r : Calendar n) {l : List (Fin n)} {i} (h : i ∈ l) :
    r i ≤ latest r l := ((latest_le ..).mp (by grind : latest r l ≤ latest r l)).2 i h

theorem latest_history {r s : Calendar n} {t} (h : SameUntil r s t)
    (l : List (Fin n)) (v : latest r l ≤ t) : latest r l = latest s l := by
  have eq : ∀ i ∈ l, r i = s i := fun i hi => h.value (Rat.le_trans (latest_ge r hi) v)
  have b : latest r l ≤ latest s l :=
    (latest_le ..).mpr ⟨latest_nonneg ..,fun i hi => by rw [eq i hi];exact latest_ge _ hi⟩
  have a : latest s l ≤ latest r l :=
    (latest_le ..).mpr ⟨latest_nonneg ..,fun i hi => by rw [←eq i hi];exact latest_ge _ hi⟩
  grind

def depotDate (d : Data n) (r : Calendar n) := latest r (cluster d none)

theorem depotDate_le (d : Data n) (r : Calendar n) : depotDate d r ≤ OPT d r := by
  apply (latest_le ..).mpr
  refine ⟨OPT_nonnegative ..,?_⟩
  intro i _
  have p := d.work_nonneg i
  have a := d.nonneg (some i) none
  have := OPT_after d r i
  grind

/-- For the offline lower-bound comparison only, retain a latest-release
    label at every nondepot location. -/
def keep (d : Data n) (r : Calendar n) (i : Fin n) : Site (size d) :=
  match locate d i with
  | none => none
  | some j => if i = winner d r j then some j else none

theorem keep_specs (d : Data n) (r : Calendar n) {i : Fin n} {j : Fin (size d)} :
    keep d r i = some j ↔ i = winner d r j := by
  constructor
  · unfold keep
    cases locate d i <;> grind
  · intro e;subst i;simp [keep,winner_in]

theorem winners_full (d : Data n) (r : Calendar n) {xs : List (Fin n)} (h : Full xs) :
    Full (xs.filterMap (keep d r)) := by
  have nd : ∀ l : List (Fin n), l.Nodup → (l.filterMap (keep d r)).Nodup := by
    intro l hh
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp hh
      rw [List.filterMap_cons]
      cases e : keep d r i with
      | none => exact ih rest
      | some j =>
        apply List.nodup_cons.mpr
        refine ⟨?_,ih rest⟩
        intro m
        obtain ⟨k,hk,hj⟩ := List.mem_filterMap.mp m
        exact fresh (by rw [(keep_specs ..).mp e,←(keep_specs ..).mp hj];exact hk)
  apply (List.perm_ext_iff_of_nodup (nd xs h.once) (List.nodup_finRange _)).mpr
  intro j
  exact ⟨fun _ => List.mem_finRange _,fun _ => List.mem_filterMap.mpr
    ⟨winner d r j,h.cover _,(keep_specs ..).mpr rfl⟩⟩

theorem winners_clock (d : Data n) (r : Calendar n)
    (x : Site (size d)) (p : Site n) {t s : Rat}
    (h : t + d.dist (expandSite d x) p ≤ s) (xs : List (Fin n)) :
    finish (reduced d) (grouped d r) x t (xs.filterMap (keep d r)) ≤
      finish d r p s xs := by
  induction xs generalizing x p t s with
  | nil =>
    have a := d.tri (expandSite d x) p none
    change t + d.dist (expandSite d x) none ≤ s + d.dist p none
    grind
  | cons i is ih =>
    rw [List.filterMap_cons, finish]
    have h1 := d.tri (expandSite d x) p (some i)
    have h2 := d.work_nonneg i
    cases e : keep d r i with
    | none =>
      apply ih
      grind
    | some j =>
      have ei := (keep_specs ..).mp e
      have same : d.dist (some i) (expandSite d (some j)) = 0 :=
        cluster_zero d ((mem_cluster ..).mpr (by rw [ei,winner_in]))
      have comp := distance_zero_right d same (expandSite d x)
      have dist : (reduced d).dist x (some j) = d.dist (expandSite d x) (some i) :=
        comp.symm
      have date : grouped d r j = r i := congrArg r ei.symm
      have back := (d.symm _ _).trans same
      rw [finish,dist,date]
      apply ih
      rw [back]
      change max _ _ + 0 + 0 ≤ _
      grind

theorem OPT_reduced_le (d : Data n) (r : Calendar n) :
    OPT (reduced d) (grouped d r) ≤ OPT d r := by
  apply Rat.le_trans (OPT_le_order _ _ (winners_full d r (optimum_full d r)))
  exact winners_clock d r none none (by change 0 + d.dist none none ≤ (0:Rat);rw [d.diag];grind) _

end OnlineRTSP
