import Word3.Cell
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter

/-! Both collision scans and the low-label search use value keys.
The inverse specification fixes a unique answer for every requested
label in the retained part. -/
namespace Word3.Labels
open Accounting Grouped

variable {H L T : Type} [DecidableEq T]
variable {a a' b' : ℤ} {S : Finset ℤ} {f : ℤ → T}

def collides (S : Finset ℤ) (f : ℤ → T) (a : ℤ) : Bool :=
  decide (∃ a' ∈ S, f a' = f a ∧ a' ≠ a)

def singles (S : Finset ℤ) (f : ℤ → T) :=
  S.filter (fun a => collides S f a = false)

theorem mem_singles : a ∈ singles S f ↔ a ∈ S ∧ collides S f a = false :=
  Finset.mem_filter

theorem unique_key (ha : a ∈ singles S f) (ha' : a' ∈ S) (eq : f a' = f a) :
    a' = a := by
  by_contra h
  have ht := (mem_singles.mp ha).2
  have hf : collides S f a = true := decide_eq_true ⟨a',ha',eq,h⟩
  exact Bool.noConfusion (hf.symm.trans ht)

def dir {l : ℕ} (v : Fin l → ℤ) (f : ℤ → T) (t : T) : Option ℤ :=
  ((List.finRange l).map v).find? (fun a => f a == t)

theorem dir_sound {l} {v : Fin l → ℤ} {t : T} (e : dir v f t = some a) :
    a ∈ keys v ∧ f a = t := by
  have hm := List.mem_of_find?_eq_some e
  simp only [List.mem_map, List.mem_finRange, true_and] at hm
  exact ⟨mem_keys.mpr hm, by simpa using List.find?_some e⟩

theorem dir_complete {l} {v : Fin l → ℤ} (ha : a ∈ singles (keys v) f) :
    dir v f (f a) = some a := by
  cases e : dir v f (f a) with
  | none =>
    have hn := List.find?_eq_none.mp e
    obtain ⟨i,hi⟩ := mem_keys.mp (mem_singles.mp ha).1
    exact (hn a (List.mem_map.mpr ⟨i,List.mem_finRange i,hi⟩) (by simp)).elim
  | some j =>
    obtain ⟨hj,he⟩ := dir_sound e
    rw [unique_key ha hj he]

def losses (S : Finset ℤ) (f : ℤ → T) : ℕ :=
  ∑ a ∈ S, (S.filter fun x => f x = f a ∧ x ≠ a).card

theorem dropped_bound (S : Finset ℤ) (f : ℤ → T) :
    (S.filter fun a => collides S f a).card ≤ losses S f := by
  calc
    _ = ∑ a ∈ S, if collides S f a then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter]; simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      split
      · rename_i h
        obtain ⟨a,ha,eq,ne⟩ := of_decide_eq_true h
        exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,eq,ne⟩⟩
      · exact Nat.zero_le _

structure Tags (H L : Type) where
  left : ℤ → H × L
  right : ℤ → H × L
  target : ℤ → H × L

variable [DecidableEq H] [DecidableEq L] [AddCommGroup H] [AddCommGroup L]
variable {x : Instance} {d b m : ℕ} {c : ℤ} {q : Carry.Pattern d}

def layout (x : Instance) (t : Tags H L) : Layout H where
  high a := (t.left a).1
  dropA := collides (keys x.A) t.left
  dropB := collides (keys x.B) t.right

def pass (t : Tags H L) (c : ℤ) (p : Pair) : Bool :=
  decide (t.left p.1 + t.right p.2 = t.target c)

def live (x : Instance) (t : Tags H L) (c : ℤ) (h : H) :=
  retained (layout x t) (pairsAll x) h (pass t c)

theorem live_iff (x : Instance) (t : Tags H L) (c : ℤ) (h : H) (p : Pair) :
    p ∈ live x t c h ↔
      p.1 ∈ singles (keys x.A) t.left ∧ p.2 ∈ singles (keys x.B) t.right ∧
      (t.left p.1).1 = h ∧ t.left p.1 + t.right p.2 = t.target c := by
  rw [live, kept, mem_pairsAll, mem_singles, mem_singles]
  simp only [layout, pass, decide_eq_true_eq]
  exact ⟨fun ⟨⟨a,b⟩,u,v,y,z⟩ => ⟨⟨a,u⟩,⟨b,v⟩,y,z⟩,
    fun ⟨⟨a,u⟩,⟨b,v⟩,y,z⟩ => ⟨⟨a,b⟩,u,v,y,z⟩⟩

theorem distinct {t : Tags H L} {h : H} {p p' : Pair}
    (r : p ∈ live x t c h) (r' : p' ∈ live x t c h) (ht : t.left p.1 = t.left p'.1) :
    p = p' := by
  obtain ⟨a1,b1,_,e⟩ := (live_iff _ _ _ _ _).mp r
  obtain ⟨a2,b2,_,e'⟩ := (live_iff _ _ _ _ _).mp r'
  have he : t.right p.2 = t.right p'.2 :=
    by rw [ht] at e; exact add_left_cancel (e.trans e'.symm)
  exact Prod.ext (unique_key a2 (mem_singles.mp a1).1 ht)
    (unique_key b2 (mem_singles.mp b1).1 he)

end Word3.Labels
