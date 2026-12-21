import Word3.LinkControl
import Word3.ProbeDirectory

/-! Relating the linked RAM representation to the stable grouping used
in the two-stage probe. Equal keys do not identify occurrence numbers. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {q : Spec}

def enumerate (a : ℕ) (body : Code) := Code.seq (inspect a false) (walk (cursor a) body)

def Stable (a : ℕ) (P : Store → Prop) : Prop :=
  ∀ m n, P m → (∀ j ≥ 18, j ≠ a+7 → n j = m j) → P n

theorem enumerate_run {V : Type} (h : Opened q D t m) (fit : Fits D.limit m)
    (key : m (q.a+6) = z) (hz : z < 2^q.d)
    (body : Code) (P : V → Store → Prop) (f : V → ℕ → V) (pay : ℕ → ℕ)
    (stable : ∀ v, Stable q.a (P v))
    (steps : ∀ i ∈ entries q.N q.code 0 z, i < q.N →
      Step (cursor q.a) body P f pay D q.C q.N i)
    (v : V) (live : P v m) :
    Achieves D (enumerate q.a body) m
      (inspectTime q.d + cost pay (entries q.N q.code 0 z) + 1) fun n =>
      P ((entries q.N q.code 0 z).foldl f v) n ∧ n (q.a+7) = 0 ∧ n (q.a+2) = q.C := by
  apply (inspect_run h fit key hz false).seq
  rintro y ⟨hy,hy',safe,keep⟩
  exact walk_run (cursor q.a) body P f pay h.room.cursor h.placed.slots
    (fun v m n hp he => stable v m n hp (fun j hj => he j (by omega)))
    _ steps v safe (stable v m y live keep) hy'.link hy (hy'.placed.index.chains z hz)

theorem enumerate_raw {V : Type} (h : Opened q D t m) (fit : Fits D.limit m)
    (key : m (q.a+6) = z) (hz : z < 2^q.d)
    (body : Code) (P : V → Store → Prop) (f : V → ℕ → V) (pay : ℕ → ℕ)
    (stable : ∀ v, Stable q.a (P v))
    (steps : ∀ i ∈ entries q.N q.code 0 z, i < q.N →
      Step (cursor q.a) body P f pay D q.C q.N i)
    (v : V) (live : P v m) :
    ∃ n duration, Run D.input D.length D.words D.limit (enumerate q.a body) m n duration ∧
    duration ≤ inspectTime q.d + 4 + ((entries q.N q.code 0 z).map (fun i => pay i + 205)).sum ∧
    P ((entries q.N q.code 0 z).foldl f v) n ∧ n (q.a+7) = 0 ∧ Fits D.limit n := by
  obtain ⟨n,c,run,le,hp,he,_⟩ := enumerate_run h fit key hz body P f pay stable steps v live
  rw [cost_eq] at le
  exact ⟨n,c,run,by omega,hp,he,run.safe fit⟩

open Finset
variable {A K : Type}

structure Stored (q : Spec) (xs : Finset A) (c : Codec K) (f : A → K) (item : ℕ → A) : Prop where
  order : (List.range q.N).map item = xs.toList
  len : q.d = c.width
  keys : ∀ i < q.N, q.code i = c.value (f (item i))

variable {xs : Finset A} {c : Codec K} {f : A → K} {item : ℕ → A}

theorem Stored.size (h : Stored q xs c f item) : q.N = xs.card := by
  simpa using congrArg List.length h.order

theorem Stored.valid (h : Stored q xs c f item) (k : K) : c.value k < 2^q.d := by
  rw [h.len];exact c.bounded _

theorem Stored.member (h : Stored q xs c f item) (hi : i < q.N) : item i ∈ xs := by
  rw [← Finset.mem_toList,h.order.symm]
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩

variable [DecidableEq K]

theorem Stored.group (h : Stored q xs c f item) (k : K) :
    (entries q.N q.code 0 (c.value k)).map item = (Radix.search c xs f k).items := by
  rw [Radix.search_items,←h.order,List.filter_map,entries,Nat.sub_zero,List.range_eq_range']
  congr 1
  apply List.filter_congr
  intro i hi
  rw [←List.range_eq_range'] at hi
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq,h.keys i (List.mem_range.mp hi),
    c.value_inj.eq_iff]

theorem Stored.count (h : Stored q xs c f item) (k : K) :
    (entries q.N q.code 0 (c.value k)).length = (Radix.search c xs f k).count := by
  classical
  have he := congrArg List.length (h.group k)
  rw [List.length_map] at he
  rw [he,←List.toFinset_card_of_nodup (Radix.search_nodup c xs f k),Radix.search_set,Radix.search_count]

theorem count_run (h : Opened q D t m) (fit : Fits D.limit m)
    (table : Stored q xs c f item) (k : K) (key : m (q.a+6) = (c.value k:ℤ)) :
    Achieves D (inspect q.a true) m (inspectTime q.d) fun y =>
      y (q.a+7) = ((Radix.search c xs f k).count:ℤ) ∧ Opened q D t y ∧ Fits D.limit y ∧
      ∀ j ≥ 18, j ≠ q.a+7 → y j = m j := by
  refine (inspect_run h fit key (table.valid k) true).imp fun y hy => ?_
  exact ⟨hy.1.trans (congrArg (fun a : ℕ => (a:ℤ)) (table.count k)),hy.2⟩

end Word3.Probe.Link
