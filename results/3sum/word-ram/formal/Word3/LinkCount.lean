import Word3.LinkSweep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! RAM count-only phase. Both key programs have explicit Run premises.
The first executes for each request, the second only for each compatible
right row. The left chain is never enumerated in this phase. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {R L : Spec} {A K E H Q : Type} {xs : Finset A} {c : Codec K}
  {f : A → K} {item : ℕ → A} [DecidableEq K]
  {ys : Finset E} {l : Codec H} {y : E → H} {ticket : ℕ → E} [DecidableEq H]
  (P : Store → Prop)

def AtRow (P : Store → Prop) (i : ℕ) (m : Store) := P m ∧ m 18 = (i:ℤ)

def RequestKey (D : Device) (R : Spec) (prep : Code) (fee i word : ℕ) : Prop :=
  ∀ m, P m → Fits D.limit m → m 18 = (i:ℤ) →
    Achieves D prep m fee fun n => P n ∧ n 18 = (i:ℤ) ∧ n 19 = m 19 ∧
      n 30 = word ∧ ∃ t, Opened R D t n

def pairVisit (r s : Code) := Code.seq r (addLengths s)
def countPass (r s : Code) := sweep (pairVisit r s)

theorem count_body (hp : Quiet P) (hr : R.a=24) (hl : L.a=32) (hlo : 40 ≤ R.C)
    (tab : Rows R xs c f item) (tickets : Rows L ys l y ticket)
    (k : K) (lookup : A → H) (prep₁ prep₂ : Code) (d₁ d₂ : ℕ)
    (first : RequestKey P D R prep₁ d₁ i (c.value k))
    (next : ∀ j < R.N, item j ∈ xs → f (item j) = k →
      KeyFor (AtRow P i) D R L prep₂ d₂ j (l.value (lookup (item j)))) :
    Body (stores P) id D (pairVisit prep₁ prep₂) i
      (d₁+lengthCost R L d₂ (Radix.search c xs f k).items.length+1)
      (tally xs c f k ys l y lookup) (tally xs c f k ys l y lookup) := by
  intro v m fit live h18 cap
  have hs : Quiet (AtRow P i) := fun m n h e =>
    ⟨hp m n h.1 e,(e 18 le_rfl (by decide) (by decide) (by decide)).trans h.2⟩
  obtain ⟨n,t₀,r₀,c₀,pn,hn,hv,key,t,openR⟩ := first m live.1 fit h18
  obtain ⟨a',t₁,r₁,c₁,⟨pa,ha⟩,hsum,_⟩ :=
    length_run hs openR hr hl hlo (r₀.safe fit) tab tickets k key lookup prep₂ d₂ next
      ⟨pn,hn⟩ (hv.trans live.2) cap
  exact ⟨_,_,r₀.seq r₁,by omega,⟨pa,hsum⟩,ha⟩

def passTime (R L : Spec) (d₁ d₂ count hits : ℕ) :=
  3 + count*(d₁+inspectTime R.d+77) + hits*(d₂+ticketTime L.d+206)

theorem passTime_exact (R L : Spec) (d₁ d₂ N : ℕ) (lens : ℕ → ℕ) :
    loopTime N (fun i => d₁+lengthCost R L d₂ (lens i)+1) =
    passTime R L d₁ d₂ N ((List.range N).map lens).sum := by
  induction N with
  | zero => simp [loopTime,passTime]
  | succ i ih =>
    unfold loopTime passTime at ih ⊢
    simp only [lengthCost,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton] at ih ⊢
    linear_combination ih

theorem run_count (hp : Quiet P) (hs : steady P)
    (hr : R.a=24) (hl : L.a=32) (hlo : 40 ≤ R.C) (hw : 18 < D.words)
    (tab : Rows R xs c f item) (tickets : Rows L ys l y ticket)
    (qs : Finset Q) (req : ℕ → Q) (ord : ((List.range N).map req).Perm qs.toList)
    (k : Q → K) (lookup : Q → A → H)
    (prep₁ prep₂ : Code) (d₁ d₂ : ℕ)
    (first : ∀ i < N, RequestKey P D R prep₁ d₁ i (c.value (k (req i))))
    (next : ∀ i < N, ∀ j < R.N, item j ∈ xs → f (item j) = k (req i) →
      KeyFor (AtRow P i) D R L prep₂ d₂ j (l.value (lookup (req i) (item j))))
    (fit : Fits D.limit m) (live : P m) (h18 : m 18 = N) (h19 : m 19 = z)
    (budget : z + (qs.toList.map (fun a => tally xs c f (k a) ys l y (lookup a))).sum ≤ D.limit) :
    Achieves D (countPass prep₁ prep₂) m
      (passTime R L d₁ d₂ qs.card
        (qs.toList.map (fun a => (Radix.search c xs f (k a)).items.length)).sum)
      fun n => P n ∧ n 18 = 0 ∧
        n 19 = ((z + (qs.toList.map (fun a => tally xs c f (k a) ys l y (lookup a))).sum:ℕ):ℤ)
        ∧ Fits D.limit n := by
  let costOf (a : Q) := tally xs c f (k a) ys l y (lookup a)
  let sizeOf (a : Q) := (Radix.search c xs f (k a)).items.length
  have e (a : Q → ℕ) : ((List.range N).map (fun i => a (req i))).sum =
      (qs.toList.map a).sum := by simpa only [List.map_map,Function.comp_def] using (ord.map a).sum_eq
  have hn : N = qs.card := by simpa using ord.length_eq
  have hd : ∀ z, steady (stores P z) :=
    fun z m n hm he => ⟨hs _ _ hm.1 he,(he 19 (by decide) (by decide)).trans hm.2⟩
  change z + (qs.toList.map costOf).sum ≤ D.limit at budget
  rw [←e] at budget
  have h := sweep_run (stores P) id (pairVisit prep₁ prep₂)
    (fun i => d₁+lengthCost R L d₂ (sizeOf (req i))+1)
    (fun i => costOf (req i)) (fun i => costOf (req i)) hw hd
    (fun _ _ _ => le_rfl) (fun i hi => count_body P hp hr hl hlo tab tickets
      (k (req i)) (lookup (req i)) prep₁ prep₂ d₁ d₂ (first i hi) (next i hi))
    z fit ⟨live,h19⟩ budget h18
  rw [passTime_exact,e sizeOf,e costOf] at h
  exact (h.le (by rw [hn])).imp fun n hs => ⟨hs.1.1,hs.2.1,hs.1.2,hs.2.2⟩

end Word3.Probe.Link
