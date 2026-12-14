import RealT4.Prepared

/-!
Raw requests can repeat arbitrarily. The suffix rank is a slot number in the
original row. Band d uses slots d-1 through 2d-2. Thus every active row has at
least d requests, even though one row may occur in several bands.
-/
namespace RealT4.AP

abbrev Ask := ℕ × ℕ

def count (Q : List Ask) (i : ℕ) := Q.countP (fun q => decide (q.1=i))

theorem count_le (Q : List Ask) (i : ℕ) : count Q i ≤ Q.length := List.countP_le_length

@[simp] theorem count_nil (i : ℕ) : count [] i = 0 := rfl
theorem count_cons (q : Ask) (qs : List Ask) (i : ℕ) :
    count (q::qs) i = count qs i + if q.1=i then 1 else 0 := by
  simp [count,List.countP_cons]

def tag : List Ask → List Query
  | [] => []
  | q::qs => (q.1,q.2,count qs q.1) :: tag qs
def bare (t : Query) : Ask := (t.1,t.2.1)
def slot (t : Query) := (t.1,t.2.2)

@[simp] theorem tag_length (Q : List Ask) : (tag Q).length = Q.length := by
  induction Q <;> simp_all [tag]

@[simp] theorem tag_forget (Q : List Ask) : (tag Q).map bare = Q := by
  induction Q <;> simp_all [tag,bare]

theorem slot_lt {Q : List Ask} {q : Query} (h : q ∈ tag Q) : q.2.2 < count Q q.1 := by
  induction Q with
  | nil => simp [tag] at h
  | cons p qs ih =>
    rw [tag] at h
    rcases List.mem_cons.mp h with rfl|he
    · simp [count_cons]
    · exact (ih he).trans_le (by rw [count_cons]; omega)

theorem slot_full {Q : List Ask} {i u : ℕ} (h : u < count Q i) :
    ∃ q ∈ tag Q, q.1=i ∧ q.2.2=u := by
  induction Q with
  | nil => simp at h
  | cons p qs ih =>
    rw [count_cons] at h
    by_cases hs : u < count qs i
    · obtain ⟨q,hq,he⟩ := ih hs
      exact ⟨q,by simp [tag,hq],he⟩
    · have he : p.1=i := by split at h <;> first | assumption | omega
      have hu : count qs i = u := by split at h <;> omega
      exact ⟨(p.1,p.2,count qs p.1),by simp [tag],he,by simp [he,hu]⟩

theorem slots_distinct (Q : List Ask) : (tag Q).Pairwise (fun q p => slot q ≠ slot p) := by
  induction Q with
  | nil => exact .nil
  | cons p qs ih =>
    rw [tag,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro q hq he
    have eq := congrArg Prod.fst he
    have eq' := congrArg Prod.snd he
    change p.1 = q.1 at eq
    change count qs p.1 = q.2.2 at eq'
    rw [eq] at eq'
    have := slot_lt hq
    omega

theorem slot_unique {Q : List Ask} {p q : Query} (hp : p ∈ tag Q) (hq : q ∈ tag Q)
    (he : p.1=q.1) (hs : p.2.2=q.2.2) : p=q := by
  induction Q with
  | nil => simp [tag] at hp
  | cons a qs ih =>
    rw [tag] at hp hq
    have ht := (List.pairwise_cons.mp (show
      ((a.1,a.2,count qs a.1)::tag qs).Pairwise _ from slots_distinct (a::qs))).1
    have hv : slot p=slot q := Prod.ext he hs
    rcases List.mem_cons.mp hp with rfl|hp <;> rcases List.mem_cons.mp hq with rfl|hq
    · rfl
    · exact False.elim (ht _ hq hv)
    · exact False.elim (ht _ hp hv.symm)
    · exact ih hp hq

def names (D : ℕ) (Q : List Ask) : List ℕ :=
  ((tag Q).filter (fun t => decide (t.2.2+1=D))).map Prod.fst

theorem names_mem {Q : List Ask} {D i : ℕ} (hd : 0 < D) :
    i ∈ names D Q ↔ D ≤ count Q i := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨hp,hk⟩ := List.mem_filter.mp hq
    have := slot_lt hp
    simp at hk
    omega
  · intro h
    obtain ⟨q,hq,hi,hu⟩ := slot_full (Q:=Q) (i:=i) (u:=D-1) (by omega)
    exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simp; omega⟩,hi⟩

theorem names_nodup (D : ℕ) (Q : List Ask) : (names D Q).Nodup := by
  unfold names List.Nodup
  rw [List.pairwise_map, List.pairwise_filter]
  apply (slots_distinct Q).imp
  intro a b h ha hb he
  simp at ha hb
  exact h (Prod.ext he (by change a.2.2=b.2.2; omega))

theorem count_total (Q : List Ask) (ids : List ℕ) (hn : ids.Nodup) :
    total ids (count Q) ≤ Q.length := by
  induction Q with
  | nil => simp [total_zero (xs:=ids) (f:=count []) (by simp)]
  | cons p qs ih =>
    have ht : total ids (count (p::qs)) =
        total ids (count qs) + total ids (fun i => if p.1=i then 1 else (0:ℕ)) := by
      unfold total
      rw [← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left (fun i _ => count_cons p qs i))
    rw [ht,List.length_cons]
    by_cases he : p.1 ∈ ids
    · rw [total_unique hn he (fun i => if p.1=i then 1 else 0)
        (fun i _ h => by simp [Ne.symm h])]
      simp [ih]
    · rw [total_zero (xs:=ids) (f:=fun i => if p.1=i then 1 else (0:ℕ))
        (by intro i hi; simp [show p.1≠i by rintro rfl; contradiction])]
      omega

theorem names_size (Q : List Ask) {D : ℕ} (hd : 0 < D) :
    (names D Q).length ≤ Q.length / D := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply le_trans _ (count_total Q _ (names_nodup D Q))
  suffices ∀ l : List ℕ, (∀ i ∈ l, D ≤ count Q i) → l.length * D ≤ total l (count Q) from
    this _ (fun _ h => (names_mem hd).mp h)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro ht
    have ho := ih (fun i hi => ht i (by simp [hi]))
    have hf := ht a (by simp)
    rw [List.length_cons, Nat.succ_mul,total_cons]; omega

def inBand (D : ℕ) (q : Query) := decide (D ≤ q.2.2+1 ∧ q.2.2+1 < 2*D)
def bandOf (q : Query) := 2^((q.2.2+1).log2)

theorem band_hit (q : Query) : inBand (bandOf q) q = true := by
  have h := (Nat.lt_log2_self (n:=q.2.2+1))
  rw [pow_succ, mul_comm] at h
  exact decide_eq_true ⟨Nat.log2_self_le (Nat.succ_ne_zero _), h⟩

theorem name_active {D : ℕ} {Q : List Ask} {q : Query} (hd : 0 < D)
    (hq : q ∈ tag Q) (ha : inBand D q = true) : q.1 ∈ names D Q :=
  (names_mem hd).mpr ((of_decide_eq_true ha).1.trans (slot_lt hq))

end RealT4.AP
