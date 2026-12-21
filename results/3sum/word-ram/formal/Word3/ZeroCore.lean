import Std

/-!
Executable scalar recovery for a terminal cell. The candidate family is independent of
the records. A successful tuple need only cover their scores, so zero padding and
repetition are harmless. All signed channels use the same unweighted support test.
-/

namespace Word3.Zero

/-- All ordered tuples of length K from 0 through B, inclusive. -/
def tuples (B : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 =>
      let rest := tuples B k
      (List.range (B+1)).flatMap (fun t => rest.map (t :: ·))

/-- Apply the factored polynomial to shifted power moments. -/
def applyRoots (m : Nat → Int) : List Nat → Nat → Int
  | [], j => m j
  | t :: ts, j => (t : Int) * applyRoots m ts j - applyRoots m ts (j+1)

def passes (u : Nat → Int) (ts : List Nat) : Bool :=
  applyRoots u (ts ++ ts) 0 == 0

def select (B K : Nat) (u : Nat → Int) : Option (List Nat) :=
  (tuples B K).find? (passes u)

def positiveRoots (ts : List Nat) : List Nat :=
  ts.filter (fun t => t != 0)

def denom : List Nat → Int
  | [] => 1
  | t :: ts => (t : Int) * denom ts

def readChannel (ts : List Nat) (v : Nat → Int) : Int :=
  let rs := positiveRoots ts
  applyRoots v rs 0 / denom rs

/-- The none branch is unreachable on valid moment arrays. -/
def recover (B K : Nat) (u v : Nat → Int) : Int :=
  match select B K u with
  | none => 0
  | some ts => readChannel ts v

def recoverPair (B K : Nat) (u v w : Nat → Int) : Int × Int :=
  match select B K u with
  | none => (0, 0)
  | some ts => (readChannel ts v, readChannel ts w)

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, h, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem length_tuples (B K : Nat) : (tuples B K).length = (B+1)^K := by
  induction K with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples]
    exact (flat_length _ _ ((B+1)^k) (fun _ => (List.length_map _).trans ih)).trans
      (by rw [List.length_range, Nat.pow_succ'])

theorem mem_tuples {B K : Nat} {ts : List Nat} :
    ts ∈ tuples B K ↔ ts.length = K ∧ ∀ t ∈ ts, t ≤ B := by
  induction K generalizing ts with
  | zero =>
    cases ts <;> simp [tuples]
  | succ k ih =>
    rw [tuples]
    constructor
    · intro h
      obtain ⟨t, ht, hts⟩ := List.mem_flatMap.mp h
      obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hts
      obtain ⟨hlen, hbound⟩ := ih.mp hys
      refine ⟨by simp [hlen], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.le_of_lt_succ (List.mem_range.mp ht)
      · exact hbound _ ha
    · rintro ⟨hlen, hbound⟩
      cases ts with
      | nil => simp at hlen
      | cons t ys =>
        refine List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le
          (hbound t (by simp))), List.mem_map.mpr ⟨ys, ih.mpr ⟨?_, ?_⟩, rfl⟩⟩
        · exact Nat.succ.inj hlen
        · exact fun a ha => hbound a (List.mem_cons_of_mem _ ha)

/-- An array may be truncated to its highest queried index. -/
theorem applyRoots_congr {u v : Nat → Int} (ts : List Nat) (j : Nat)
    (h : ∀ l ≤ j + ts.length, u l = v l) :
    applyRoots u ts j = applyRoots v ts j := by
  induction ts generalizing j with
  | nil => exact h j (Nat.le_refl _)
  | cons t ts ih =>
    simp only [List.length_cons] at h
    rw [applyRoots, applyRoots, ih j (fun l hl => h l (by omega)),
      ih (j+1) (fun l hl => h l (by omega))]

theorem select_congr {B K : Nat} {u v : Nat → Int} (h : ∀ j ≤ 2*K, u j = v j) :
    select B K u = select B K v := by
  have hfind : ∀ xs : List (List Nat), (∀ ts ∈ xs, ts.length = K) →
      xs.find? (passes u) = xs.find? (passes v) := by
    intro xs
    induction xs with
    | nil => intro; rfl
    | cons ts xs ih =>
      intro hx
      have hh := hx ts (by simp)
      have he : passes u ts = passes v ts := by
        unfold passes
        rw [applyRoots_congr (u := u) (v := v) (ts ++ ts) 0
          (fun j hj => h j (by simpa [hh, Nat.two_mul] using hj))]
      simp only [List.find?_cons, he, ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))]
  exact hfind _ (fun _ ht => (mem_tuples.mp ht).1)

theorem readChannel_congr {K : Nat} {u v : Nat → Int} (ts : List Nat)
    (ht : ts.length = K) (h : ∀ j ≤ K, u j = v j) :
    readChannel ts u = readChannel ts v := by
  have hle : (positiveRoots ts).length ≤ K := ht ▸ List.length_filter_le _ ts
  simp only [readChannel]
  rw [applyRoots_congr (u := u) (v := v) (positiveRoots ts) 0
    (fun j hj => h j (by omega))]

end Word3.Zero
