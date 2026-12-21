import Word3.LinkDirectory
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic

/-! A physical stream only has to enumerate the finite input rows once.
Its order is arbitrary, not a call to the order chosen for the proof
finset. The occurrence chain preserves the physical order. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {q : Spec} {A K : Type}

structure Rows (q : Spec) (xs : Finset A) (c : Codec K) (f : A → K) (item : ℕ → A) : Prop where
  order : ((List.range q.N).map item).Perm xs.toList
  depth : q.d = c.width
  keys : ∀ i < q.N, q.code i = c.value (f (item i))

variable {xs : Finset A} {c : Codec K} {f : A → K} {item : ℕ → A}

theorem rows_of_stored (h : Stored q xs c f item) : Rows q xs c f item :=
  ⟨h.order ▸ List.Perm.refl _,h.len,h.keys⟩

theorem Rows.size (h : Rows q xs c f item) : q.N = xs.card := by
  simpa only [List.length_map,List.length_range,Finset.length_toList] using h.order.length_eq

theorem Rows.valid (h : Rows q xs c f item) (k : K) : c.value k < 2^q.d := by
  rw [h.depth];exact c.bounded _

theorem Rows.member (h : Rows q xs c f item) (hi : i < q.N) : item i ∈ xs := by
  rw [← Finset.mem_toList,← h.order.mem_iff]
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩

theorem Rows.row_ok (h : Rows q xs c f item) (k : K)
    (hi : i ∈ entries q.N q.code 0 (c.value k)) : i < q.N ∧ item i ∈ xs ∧ f (item i) = k := by
  obtain ⟨_,hb,ht⟩ := (mem_entries (Nat.zero_le _)).mp hi
  exact ⟨hb,h.member hb,c.value_inj ((h.keys i hb).symm.trans ht)⟩

variable [DecidableEq K]

theorem Rows.group (h : Rows q xs c f item) (k : K) :
    ((entries q.N q.code 0 (c.value k)).map item).Perm (Radix.search c xs f k).items := by
  rw [Radix.search_items]
  apply List.Perm.trans _ (h.order.filter (fun x => decide (f x=k)))
  apply List.Perm.of_eq
  rw [List.filter_map,entries,Nat.sub_zero,List.range_eq_range']
  congr 1
  apply List.filter_congr
  intro i hi
  rw [←List.range_eq_range'] at hi
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq,h.keys i (List.mem_range.mp hi),
    c.value_inj.eq_iff]

theorem Rows.count (h : Rows q xs c f item) (k : K) :
    (entries q.N q.code 0 (c.value k)).length = (Radix.search c xs f k).count := by
  classical
  have he := (h.group k).length_eq
  rw [List.length_map] at he
  rw [he,←List.toFinset_card_of_nodup (Radix.search_nodup c xs f k),Radix.search_set,Radix.search_count]

theorem Rows.sum {V : Type} [AddCommMonoid V] (h : Rows q xs c f item)
    (k : K) (g : A → V) :
    ((entries q.N q.code 0 (c.value k)).map (fun i => g (item i))).sum =
      ((Radix.search c xs f k).items.map g).sum := by
  simpa only [List.map_map,Function.comp_def] using ((h.group k).map g).sum_eq

theorem Rows.price (h : Rows q xs c f item) (k : K) (p : A → ℕ) :
    cost (fun i => p (item i)) (entries q.N q.code 0 (c.value k)) =
    3 + ((Radix.search c xs f k).items.map (fun a => p a + 205)).sum := by
  rw [cost_eq,h.sum k (fun a => p a + 205)]

end Word3.Probe.Link
