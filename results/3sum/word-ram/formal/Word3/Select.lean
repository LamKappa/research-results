import Word3.Readback

/-! A source scan retains one representative for each nonempty collision
part. Its cost is paid by the deleted-row count. For a retained part we
scan low labels only when a positive count has first been discovered. -/
namespace Word3.Select
open Readback Accounting Carry Labels Witness

abbrev Lane (d : ℕ) (H : Type) := Pattern d × Option (Option H)

variable {H L : Type} [DecidableEq H] [DecidableEq L] [AddCommGroup H] [AddCommGroup L]
variable {x : Instance} {d b m p n K κ h : ℕ} {c : ℤ} {q : Pattern d}
variable {tags : Pattern d → Tags H L} {sheet : Pattern d → Sheet H}

structure Access (d : ℕ) (H L : Type) where
  directs : Pattern d → Bool → Option Pair
  maps : Pattern d → Dictionaries H L
  low : List L

structure Ready (x : Instance) (b m : ℕ) (c : ℤ) (tags : Pattern d → Tags H L)
    (A : Access d H L) : Prop where
  each : ∀ u, u ∈ A.low
  inverse : ∀ q, Lookup x (tags q) (A.maps q)
  direct : ∀ q j, (∃ r ∈ pieces x (tags q) c (if j then some none else none), good b m c q r) →
    ∃ r, A.directs q j = some r ∧ Valid x b m c q r

def resolve (b m : ℕ) (c : ℤ) (tags : Pattern d → Tags H L)
    (A : Access d H L) (a : Lane d H) : Option Pair :=
  match a.2 with
  | none => A.directs a.1 false
  | some none => A.directs a.1 true
  | some (some e) => scan A.low (A.maps a.1) ((tags a.1).target c) e b m c a.1

theorem resolve_ok {A : Access d H L} (hb : 0 < b) (hp : 4*b < p)
    (hs : Consistent x b m p K c tags sheet) (ha : Ready x b m c tags A) (a : Lane d H)
    (hy : 0 < (eval b m K c sheet a).1) :
    ∃ r, resolve b m c tags A a = some r ∧ Valid x b m c a.1 r := by
  have he := (positive hb hp hs a).mp hy
  rcases a with ⟨q,_|(_|i)⟩
  · exact ha.direct q false he
  · exact ha.direct q true he
  · rw [eval_eq hb hp hs] at hy
    exact scan_pos ha.each (ha.inverse q) hy

structure Row where
  count : ℤ
  weight : ℤ
  left : ℤ
  right : ℤ
  deriving DecidableEq

def row (x : Instance) (k : Fin x.c) (z : Row) : Prop :=
  z.count = ((x.pairs k).length : ℤ) ∧ z.weight = x.weighted k ∧
    (if x.pairs k = [] then z.left = 0 ∧ z.right = 0
     else ∃ i j, x.A i + x.B j = x.C k ∧
       z.left = (i.val : ℤ) + 1 ∧ z.right = (j.val : ℤ) + 1)

def getRef (x : Instance) (r : Pair) : ℤ × ℤ :=
  match Grouped.representative x.A r.1, Grouped.representative x.B r.2 with
  | some i, some j => ((i.val:ℤ)+1,(j.val:ℤ)+1)
  | _, _ => (0,0)

/-- data selects a row by its *count*. The signed sum is never used as
a branch predicate. There is at most one call to resolve per request. -/
def finish (b m K : ℕ) (c : ℤ) (tags : Pattern d → Tags H L)
    (A : Access d H L) (sheet : Pattern d → Sheet H) (order : List (Lane d H))
    (representatives : Pair → ℤ × ℤ) : Row :=
  let entries := eval b m K c sheet
  let sum := (order.map entries).sum
  let addr := order.find? (fun i => 0 < (entries i).1)
  let pair := addr.bind (resolve b m c tags A)
  let wit := (pair.map representatives).getD (0,0)
  ⟨sum.1,sum.2,wit.1,wit.2⟩

structure Enumeration (α : Type) (us : List α) : Prop where
  mem : ∀ x, x ∈ us
  uniq : us.Nodup

variable [Fintype H]

private theorem tallies {order : List (Lane d H)} (ho : Enumeration _ order)
    (hx : Admissible x n κ h) (hb : 0 < b) (hp : 4*b < p) (hd : 4*n^κ < b^(d+1))
    (k : Fin x.c) (hs : Consistent x b (n^κ) p K (x.C k) tags sheet) :
    (order.map (eval b (n^κ) K (x.C k) sheet)).sum =
        (((x.pairs k).length : ℤ), x.weighted k) := by
  rw [← List.sum_toFinset _ ho.uniq,
      (show order.toFinset = Finset.univ by ext i; simp [ho.mem i])]
  exact totals hx hb hp hd k hs

theorem finish_correct {order : List (Lane d H)} (ho : Enumeration _ order)
    (hx : Admissible x n κ h) (hb : 0 < b) (hp : 4*b < p) (hd : 4*n^κ < b^(d+1))
    (k : Fin x.c) (hs : Consistent x b (n^κ) p K (x.C k) tags sheet)
    {A : Access d H L} (ha : Ready x b (n^κ) (x.C k) tags A) :
    row x k (finish b (n^κ) K (x.C k) tags A sheet order (getRef x)) := by
  have ht := tallies ho hx hb hp hd k hs
  simp only [row, finish, ht, true_and]
  let test : Lane d H → Bool :=
    fun i => decide (0 < (eval b (n^κ) K (x.C k) sheet i).1)
  cases e : order.find? test with
  | none =>
    have hz : ∀ i, (eval b (n^κ) K (x.C k) sheet i).1 = 0 := by
      intro i
      have htest := List.find?_eq_none.mp e i (ho.mem i)
      have lo := nonnegative hb hp hs i
      change ¬ decide (0 < (eval b (n^κ) K (x.C k) sheet i).1) = true at htest
      simp only [decide_eq_true_eq] at htest
      omega
    have hold := congrArg Prod.fst (totals hx hb hp hd k hs)
    simp only [Prod.fst_sum,hz,Finset.sum_const_zero] at hold
    have empty : x.pairs k = [] := by simpa using hold.symm
    simp only [empty, ↓reduceIte]
    exact ⟨rfl,rfl⟩
  | some addr =>
    have htest : 0 < (eval b (n^κ) K (x.C k) sheet addr).1 :=
      by simpa [test] using List.find?_some e
    obtain ⟨r,hr,hv⟩ := resolve_ok hb hp hs ha addr htest
    obtain ⟨i,j,hi,hj,hij⟩ := to_indices hx hb hd hv
    have hne : x.pairs k ≠ [] :=
      fun h => (Instance.empty_iff _ _).mp h ⟨i,j,hij⟩
    simp only [hne, ↓reduceIte]
    exact ⟨i,j,hij,by simp [hr, getRef, hi, hj],by simp [hr, getRef, hi, hj]⟩

def Serialized (x : Instance) (rs : Fin x.c → Row) (out : Ram.Store) : Prop :=
  ∀ k, out (4*k.val) = (rs k).count ∧ out (4*k.val+1) = (rs k).weight ∧
    out (4*k.val+2) = (rs k).left ∧ out (4*k.val+3) = (rs k).right

theorem serialized_correct {rs : Fin x.c → Row} {out : Ram.Store}
    (rows : ∀ k, row x k (rs k)) (write : Serialized x rs out) :
    x.Answers out := by
  intro k
  obtain ⟨h1,h2,h3,h4⟩ := write k
  rw [h1,h2,h3,h4]
  exact rows k

end Word3.Select
