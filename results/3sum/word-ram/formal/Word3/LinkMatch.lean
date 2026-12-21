import Word3.LinkLength
import Word3.ProbeScan

/-! Query one right bucket. For every matching right occurrence perform
a charged key computation and one count-only ticket query. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {R L : Spec} {A K E H : Type} {xs : Finset A} {c : Codec K}
  {f : A → K} {item : ℕ → A} [DecidableEq K]
  {ys : Finset E} {l : Codec H} {y : E → H} {ticket : ℕ → E} [DecidableEq H]

def addLengths (prep : Code) := enumerate 24 (.seq prep countTicket)

def lengthCost (R L : Spec) (fee matchesN : ℕ) :=
  inspectTime R.d + 4 + (fee + ticketTime L.d + 206)*matchesN

noncomputable def tally (xs : Finset A) (c : Codec K) (f : A → K) (k : K)
    (ys : Finset E) (l : Codec H) (y : E → H) (lookup : A → H) :=
  ((Radix.search c xs f k).items.map (fun a => (Radix.search l ys y (lookup a)).count)).sum

theorem map_sum_const (xs : List A) (n : ℕ) : (xs.map (fun _ => n)).sum = n * xs.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem length_run {P : Store → Prop} (hp : Quiet P) (h : Opened R D t m)
    (ha : R.a=24) (hb : L.a=32) (hl : 40 ≤ R.C) (fit : Fits D.limit m)
    (tab : Rows R xs c f item) (tickets : Rows L ys l y ticket)
    (k : K) (key : m 30 = (c.value k:ℤ)) (lookup : A → H)
    (prep : Code) (fee : ℕ)
    (hk : ∀ i < R.N, item i ∈ xs → f (item i) = k →
      KeyFor P D R L prep fee i (l.value (lookup (item i))))
    (live : P m) (hx : m 19 = z)
    (cap : z + tally xs c f k ys l y lookup ≤ D.limit) :
    Achieves D (addLengths prep) m
      (lengthCost R L fee (Radix.search c xs f k).items.length) fun n =>
      P n ∧ n 19 = ((z+tally xs c f k ys l y lookup:ℕ):ℤ) ∧ Fits D.limit n := by
  let F (a : A) := (Radix.search l ys y (lookup a)).count
  have hkey : m (R.a+6) = (c.value k:ℤ) := by rw [ha];exact key
  have hs : ∀ v, Stable R.a (stores P v) := by rw [ha];exact hp.stable
  have hm (i : ℕ) (hi : i < R.N) (hx : item i ∈ xs) (he : f (item i)=k) :
      Apply (stores P) id (cursor R.a) (.seq prep countTicket) D R.C R.N i
        (fee+ticketTime L.d+1) (F (item i)) (F (item i)) := by
    rw [ha]
    exact count_step hp hl hb tickets (lookup (item i)) (hk i hi hx he)
  have hu := gather (stores P) id (.seq prep countTicket) h fit tab k hkey hs
    (fun _ => fee + ticketTime L.d + 1) F F (fun _ _ _ _ => le_rfl) hm z ⟨live,hx⟩ cap
  rw [ha,priced,map_sum_const] at hu
  refine (hu.le ?_).imp (fun n hn => ⟨hn.1.1,hn.1.2,hn.2.2⟩)
  unfold lengthCost
  exact le_rfl

end Word3.Probe.Link
