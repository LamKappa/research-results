import Evidence.OnePrime
namespace Evidence.Band
open RealT4 RealT4.AP RealT4.Machine

/-- Inactive rows have address s. The second transform only reads
addresses below s. No dense table of original names is built. -/
def assign (h : ℕ) : List ℕ → ℕ → Machine.Tree ℕ → Machine.Tree ℕ
  | [],_,t => t
  | i::is,j,t => assign h is (j+1) (Tree.write h i j t)

def directory (h : ℕ) (ids : List ℕ) := assign h ids 0 .empty
def lookup (h s : ℕ) (t : Machine.Tree ℕ) (i : ℕ) := Tree.fetch h i t s

variable {u s D : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

theorem rank_aux {h : ℕ} (ids : List ℕ) (hn : ids.Nodup) (hk : ∀ i ∈ ids, i < 2^h)
    (j : ℕ) (t : Machine.Tree ℕ) {a : ℕ} (ha : a < 2^h) :
    Tree.fetch h a (assign h ids j t) s =
      if a ∈ ids then j+ids.idxOf a else Tree.fetch h a t s := by
  induction ids generalizing j t with
  | nil => simp [assign]
  | cons i ids ih =>
    obtain ⟨hf,hn⟩ := List.nodup_cons.mp hn
    have hi := hk i (by simp)
    rw [assign,ih hn (fun k h => hk k (by simp [h])),Tree.fetch_write ha hi]
    by_cases he : i=a
    · subst i; simp [hf]
    · rw [List.idxOf_cons_ne ids he]
      by_cases hj : a ∈ ids <;> simp [Ne.symm he,hj,show j+1+ids.idxOf a=j+(ids.idxOf a+1) by omega]

def route (u s D : ℕ) (Q : List Ask) :=
  lookup (depth u) s (directory (depth u) (names D Q))

theorem rank_get (h : AP.RawOK u 1 X Y Q) {a : ℕ} (ha : a ≤ lim u) :
    route u s D Q a =
    if a ∈ names D Q then (names D Q).idxOf a else s := by
  have h₁ : ∀ i ∈ names D Q, i < 2^(depth u) := fun i hi => (h.keys D i hi).trans_lt (layout u).full
  rw [route,lookup,directory,rank_aux _ (names_nodup D Q) h₁ _ _
    ((ha.trans (fits_lim u)).trans_lt (layout u).full)]
  simp

structure Group (u s D : ℕ) (X : List Left) (Y : List Right) (Q : List Ask) : Prop where
  ok : AP.RawOK u 1 X Y Q
  pos : 0 < D
  cap : Q.length/D ≤ s
  left : ∀ x ∈ X, x.2.2.2 = 1
  right : ∀ y ∈ Y, y.2.2 = 1

def qualify (D : ℕ) (qs : List Query) := qs.filter (inBand D)
def jobs (D : ℕ) (Q : List Ask) := qualify D (tag Q)
def slotOf (D : ℕ) (q : Query) := q.2.2+1-D

variable (G : Group u s D X Y Q)
include G
theorem active {q : Query} (hq : q ∈ jobs D Q) :
    q.1 ∈ names D Q ∧ slotOf D q < D ∧ route u s D Q q.1 < s := by
  obtain ⟨hs,ht⟩ := List.mem_filter.mp hq
  have hn := name_active G.pos hs ht
  refine ⟨hn,by have := of_decide_eq_true ht; unfold slotOf; omega,?_⟩
  rw [rank_get G.ok (G.ok.tag_ok hs).1,ite_eq_left hn]
  exact (List.idxOf_lt_length_iff.mpr hn).trans_le ((names_size Q G.pos).trans G.cap)

theorem same {q : Query} (hq : q ∈ jobs D Q) {i : ℕ} (hi : i ≤ lim u) :
    route u s D Q i = route u s D Q q.1 ↔ i=q.1 := by
  have hn := (active G hq).1
  have ht := (active G hq).2.2
  constructor
  · intro he
    rw [rank_get G.ok hi] at he
    by_cases ha : i ∈ names D Q
    · rw [ite_eq_left ha,rank_get G.ok (G.ok.tag_ok (List.mem_filter.mp hq).1).1,ite_eq_left hn] at he
      have a := List.idxOf_lt_length_iff.mpr ha
      have b := List.idxOf_lt_length_iff.mpr hn
      have hidx : (⟨_,a⟩:Fin (names D Q).length) = ⟨_,b⟩ := Fin.ext he
      exact (List.idxOf_get a).symm.trans ((congrArg (names D Q).get hidx).trans (List.idxOf_get b))
    · rw [ite_eq_right ha] at he; omega
  · rintro rfl; rfl

omit G in
theorem uniq {q t : Query} (hq : q ∈ jobs D Q) (ht : t ∈ jobs D Q)
    (he : q.1=t.1) (hv : slotOf D q = slotOf D t) : q=t := by
  obtain ⟨i,j⟩ := List.mem_filter.mp hq
  obtain ⟨k,l⟩ := List.mem_filter.mp ht
  simp only [inBand,decide_eq_true_eq] at j l
  unfold slotOf at hv
  exact slot_unique i k he (by omega)

omit G in
theorem uniqueJobs (D : ℕ) (Q : List Ask) : (jobs D Q).Nodup :=
  (List.Nodup.filter _ (show (tag Q).Nodup from
    (slots_distinct Q).imp fun h e => h (congrArg slot e)))

end Evidence.Band
