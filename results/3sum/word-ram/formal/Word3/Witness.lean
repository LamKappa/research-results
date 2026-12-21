import Word3.Labels

/-! A positive cell requires just one low-label search. The search
uses the inverse dictionaries, not an enumeration of the source pairs.
A dictionary may be implemented differently from its specification. -/
namespace Word3.Witness
open Carry Grouped Accounting Labels

variable {H L : Type} [DecidableEq H] [DecidableEq L] [AddCommGroup H] [AddCommGroup L]
variable {x : Instance} {d b m p n κ h : ℕ} {c : ℤ} {q : Pattern d}

structure Dictionaries (H L : Type) where
  left : H × L → Option ℤ
  right : H × L → Option ℤ

def build (x : Instance) (t : Tags H L) : Dictionaries H L :=
  ⟨dir x.A t.left, dir x.B t.right⟩

structure Lookup (x : Instance) (t : Tags H L) (D : Dictionaries H L) : Prop where
  inA : ∀ {y a}, D.left y = some a → a ∈ keys x.A
  inB : ∀ {y a}, D.right y = some a → a ∈ keys x.B
  hitA : ∀ {a}, a ∈ singles (keys x.A) t.left → D.left (t.left a) = some a
  hitB : ∀ {a}, a ∈ singles (keys x.B) t.right → D.right (t.right a) = some a

omit [AddCommGroup H] [AddCommGroup L] in
theorem build_lookup (x : Instance) (t : Tags H L) : Lookup x t (build x t) where
  inA ha := (dir_sound (v := x.A) (f := t.left) ha).1
  inB hb := (dir_sound (v := x.B) (f := t.right) hb).1
  hitA ha := dir_complete ha
  hitB hb := dir_complete hb

variable {D : Dictionaries H L} {t : Tags H L} {e : H}

def trial (D : Dictionaries H L) (target : H × L) (e : H)
    (b m : ℕ) (c : ℤ) (q : Pattern d) (u : L) : Option Pair := do
  let a ← D.left (e,u)
  let b' ← D.right (target-(e,u))
  if good b m c q (a,b') then some (a,b') else none

def Valid (x : Instance) (b m : ℕ) (c : ℤ) (q : Pattern d) (r : Pair) :=
  r ∈ pairsAll x ∧ good b m c q r

theorem trial_sound (Dspec : Lookup x t D) {u : L} {r : Pair}
    (ok : trial D (t.target c) e b m c q u = some r) :
    Valid x b m c q r := by
  cases l : D.left (e,u) with
  | none => simp [trial, l] at ok
  | some a =>
    cases rr : D.right (t.target c-(e,u)) with
    | none => simp [trial, l, rr] at ok
    | some y =>
      by_cases g : good b m c q (a,y)
      · simp [trial, l, rr, g] at ok
        subst r
        exact ⟨mem_pairsAll.mpr ⟨Dspec.inA l,Dspec.inB rr⟩,g⟩
      · simp [trial, l, rr, g] at ok

theorem trial_complete (Dspec : Lookup x t D) {r : Pair}
    (cell : r ∈ live x t c e) (g : good b m c q r) :
    trial D (t.target c) e b m c q (t.left r.1).2 = some r := by
  obtain ⟨ha,hb,key,rel⟩ := (live_iff _ _ _ _ _).mp cell
  have pair : (e,(t.left r.1).2) = t.left r.1 := by rw [← key]
  have dif : t.target c - t.left r.1 = t.right r.2 := by rw [← rel, add_sub_cancel_left]
  simp [trial, pair, dif, Dspec.hitA ha, Dspec.hitB hb, g]

def scan (us : List L) (D : Dictionaries H L) (target : H × L) (e : H)
    (b m : ℕ) (c : ℤ) (q : Pattern d) :=
  us.findSome? (trial D target e b m c q)

theorem scan_sound {us : List L} {r : Pair} (Dspec : Lookup x t D)
    (ok : scan us D (t.target c) e b m c q = some r) :
    Valid x b m c q r := by
  obtain ⟨u,_,hu⟩ := List.exists_of_findSome?_eq_some ok
  exact trial_sound Dspec hu

private theorem finds {α β : Type} {xs : List α} {f : α → Option β} {a b}
    (ha : a ∈ xs) (hf : f a = some b) : ∃ y, xs.findSome? f = some y := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    cases e : f x with
    | some t => exact ⟨t,by simp [e]⟩
    | none =>
      have hne : a ≠ x := by rintro rfl; rw [e] at hf; contradiction
      simpa [e] using ih ((List.mem_cons.mp ha).resolve_left hne)

theorem accepted_pos {s : Finset Pair} (hs : s ⊆ pairsAll x) :
    0 < accepted b m c q s (countWeight x) ↔ ∃ r ∈ s, good b m c q r := by
  constructor
  · intro h
    by_contra hn
    have hz : accepted b m c q s (countWeight x) = 0 :=
      Finset.sum_eq_zero fun i hi => ite_eq_right (fun g => hn ⟨i,hi,g⟩)
    exact (ne_of_gt h) hz
  · rintro ⟨r,hr,hg⟩
    apply Finset.sum_pos'
    · intro i hi
      split
      · exact (count_pos (hs hi)).le
      · exact le_rfl
    · exact ⟨r,hr,by simpa [hg] using count_pos (hs hr)⟩

theorem scan_pos {us : List L} (hu : ∀ i, i ∈ us) (Dspec : Lookup x t D)
    (hpos : 0 < accepted b m c q (live x t c e) (countWeight x)) :
    ∃ r, scan us D (t.target c) e b m c q = some r ∧ Valid x b m c q r := by
  have sub : live x t c e ⊆ pairsAll x :=
    fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  obtain ⟨r,hr,hg⟩ := (accepted_pos sub).mp hpos
  obtain ⟨r',e'⟩ := finds (hu _) (trial_complete Dspec hr hg)
  exact ⟨r',e',scan_sound Dspec e'⟩

omit [DecidableEq H] [DecidableEq L] [AddCommGroup H] [AddCommGroup L] in
theorem to_indices {r : Pair} {k : Fin x.c} (hx : Admissible x n κ h)
    (hb : 0 < b) (hs : 4*n^κ < b^(d+1)) (hr : Valid x b (n^κ) (x.C k) q r) :
    ∃ i j, representative x.A r.1 = some i ∧ representative x.B r.2 = some j ∧
      x.A i + x.B j = x.C k := by
  obtain ⟨hm,hg⟩ := hr
  obtain ⟨ha,hb'⟩ := mem_pairsAll.mp hm
  obtain ⟨i,hi,rA⟩ := rep_ok ha
  obtain ⟨j,hj,rB⟩ := rep_ok hb'
  unfold good at hg
  rw [← rA, ← rB] at hg
  exact ⟨i,j,hi,hj,((signed_iff hb hs (hx.valuesA i) (hx.valuesB j)
    (hx.valuesC k) q).mp hg).1⟩

end Word3.Witness
