import Candidate.Tickets

namespace OnlineRTSP.Deterministic

def heard (k : Nat) : List Nat → List Nat
  | [] => []
  | j::is => if j=k then [j] else j::heard k is

theorem heard_prefix (k : Nat) (l : List Nat) : heard k l <+: l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons j js ih =>
    rw [heard];split
    · exact ⟨js,rfl⟩
    · obtain ⟨t,v⟩ := ih
      exact ⟨t,by rw [List.cons_append,v]⟩

theorem heard_self {k : Nat} {l : List Nat} (v : k ∈ l) : k ∈ heard k l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [heard];split
    · simp_all
    · exact .tail _ (ih ((List.mem_cons.mp v).resolve_left (by grind)))

theorem heard_last {k : Nat} {l : List Nat} (d : l.Nodup)
    (t : l.getLast?=some k) : heard k l = l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    have nx := List.nodup_cons.mp d
    cases xs with
    | nil =>
      simp at t
      simp [heard,t]
    | cons y ys =>
      have h : (y::ys).getLast?=some k := t
      have m : k ∈ y::ys := List.mem_of_getLast? h
      have e : x ≠ k := by intro k;subst x;exact nx.1 m
      rw [heard,ite_eq_right e,ih nx.2 h]

def subtotal (o : List Nat) (p : Cash) :=
  total (fun j => if o.contains j.val then p.live j else 0)

def readAt (o : List Nat) (p : Cash) (i : Index) := subtotal (heard i.val o) p

theorem charge_eval (o : List Nat) (z : Record16) (p : Cash) (i : Index) :
    (observedCharge o i true).value z p = subtotal o p ∧
    (observedCharge o i false).value z p = p.live i := by
  refine ⟨?_,fee_feature z p (.live i)⟩
  rw [observedCharge,fee_sum,subtotal]
  apply congrArg total
  funext j
  split
  · exact fee_feature z p (.live j)
  · exact fee_zero z p

theorem subtotal_le (o : List Nat) (p : Cash) (positive : ∀ i, 0 ≤ p.old i)
    (cap : ∀ i, p.live i ≤ p.old i) : subtotal o p ≤ total p.old := by
  have h (i : Index) : (if o.contains i.val then p.live i else 0) ≤ p.old i := by
    split
    · exact cap i
    · exact positive i
  have a:=h 0;have b:=h 1;have c:=h 2;have d:=h 3
  unfold subtotal total;grind

theorem subtotal_ge {o : List Nat} {p : Cash} (n : ∀ i, 0 ≤ p.live i) (i : Index)
    (m : i.val ∈ o) : p.live i ≤ subtotal o p := by
  let u : Point := fun j => if o.contains j.val then p.live j else 0
  have f (j) : 0 ≤ u j := by unfold u;split;exact n j;exact Rat.le_refl
  have a:=f 0;have b:=f 1;have c:=f 2;have d:=f 3
  have e : p.live i=u i := by simp [u,m]
  change p.live i ≤ total u
  rw [e];unfold total
  rcases choices i with rfl|rfl|rfl|rfl <;> grind

theorem stamp_history {o : List Nat} (nd : o.Nodup) (z : Record16) {p : Cash}
    (n : ∀ i, 0 ≤ p.live i) (i : Index) (m : i.val ∈ o) (last : Bool)
    (endOnly : last=true → o.getLast?=some i.val) :
    (observedCharge o i last).value z p ≤ readAt o p i := by
  unfold readAt
  cases last with
  | false => rw [(charge_eval ..).2];exact subtotal_ge n i (heard_self m)
  | true => rw [(charge_eval ..).1,heard_last nd (endOnly rfl)];exact Rat.le_refl

theorem subtotal_agrees {o : List Nat} {p p' : Cash}
    (live : ∀ i : Index, i.val ∈ o → p.live i=p'.live i) : subtotal o p = subtotal o p' := by
  unfold subtotal
  apply congrArg total
  funext i
  split
  · exact live i (by simpa using ‹o.contains i.val = true›)
  · rfl

def readStop (o : List Nat) (p : Cash) : Option Index → Rat
  | none => 0
  | some i => readAt o p i

def willPass (z : Record16) (p : Cash) (c : Halves) (o : List Nat) (a : Action) :=
  a.allowed z p c (readStop o p a.stop)

theorem pass_observable (z : Record16) (c : Halves) (a : Action)
    {p p' : Cash} (e : p.old=p'.old) (r : p.reserve=p'.reserve)
    {o : List Nat} (live : ∀ i, a.stop=some i →
      p.live i=p'.live i ∧ ∀ j : Index, j.val ∈ heard i.val o → p.live j=p'.live j) :
    willPass z p c o a = willPass z p' c o a := by
  unfold willPass Action.allowed
  apply congrArg (passes z)
  apply Action.observable _ _ _ _ e r
  intro i h
  refine ⟨(live i h).1,?_⟩
  rw [h]
  exact subtotal_agrees (live i h).2

end OnlineRTSP.Deterministic
