import Word3.ZeroRamCorrect
import Word3.ZeroRamRows

/-!
Concrete interface between readout generation and terminal recovery. A packet's
two data columns are actual signed bilinear readouts and target coefficients in
the same deterministic order. The program receives neither moments nor answers.
-/

namespace Word3.Zero.Low.Packet

open Word3.Ram

variable {α β : Type*} {d j J K c A D N h L p a base s R : ℕ} {I m : Store}

def column (z : Digits d) (j : ℕ) (vals : List ℤ) : Row :=
  List.zipWith (fun t v => (v, evalFactor zTerm z t)) (terms d j) vals

def columns (J : ℕ) (z : Digits d) (rs : Rows) : List Row :=
  (List.range (J+1)).map fun j => column z j (rs.getD j [])

def packet (K : ℕ) (z : Digits d) (u v w : Rows) : List Row :=
  columns (2*K) z u ++ (columns K z v ++ columns K z w)

theorem column_total (z : Digits d) (j : ℕ) (vals : List ℤ) :
    total (column z j vals) = evalRow z j vals := by
  simp [column, total, evalRow, List.map_zipWith]

theorem columns_total (J : ℕ) (z : Digits d) (rs : Rows) :
    (columns J z rs).map total = table J z rs := by
  simp [columns, table, Function.comp_def, column_total]

theorem columns_length (J : ℕ) (z : Digits d) (rs : Rows) :
    (columns J z rs).length = J+1 := by simp [columns]

theorem packet_length (K : ℕ) (z : Digits d) (u v w : Rows) :
    (packet K z u v w).length = 4*K+3 := by
  simp only [packet, List.length_append, columns_length]
  omega

theorem column_spec (z : Digits d) (f : (j : ℕ) → Term d j → ℤ) (j : ℕ) :
    column z j (rowSpec f j) =
      (terms d j).map (fun t => (f j t, factor zTerm z t)) := by
  simp only [column, rowSpec, List.zipWith_map_right, List.zipWith_self, evalFactor_eq]

theorem columns_entries (z : Digits d) (f : (j : ℕ) → Term d j → ℤ) (J : ℕ) :
    entries (columns J z (rowsSpec J f)) = queries d J := by
  unfold entries columns queries
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_def, rowsSpec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (List.mem_range.mp hj), Option.map_some, Option.getD_some, column_spec,
    List.length_map, terms_length]

def requestCount (d K : ℕ) := queries d (2*K) + queries d K + queries d K

theorem packet_entries (z : Digits d) (f g a : (j : ℕ) → Term d j → ℤ) (K : ℕ) :
    entries (packet K z (rowsSpec (2*K) f) (rowsSpec K g) (rowsSpec K a)) =
      requestCount d K := by
  have he (xs ys : List Row) : entries (xs ++ ys) = entries xs + entries ys := by
    simp [entries]
  rw [packet, he, he, columns_entries, columns_entries, columns_entries, requestCount, Nat.add_assoc]

theorem column_small {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f : α → ℤ} {g : β → ℤ}
    (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hr : r.card ≤ N^2)
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hz : ∀ l, (z l).natAbs ≤ A)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ N^h) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ N^h)
    (hj : j ≤ 2*K) (hL : 2^magnitudeBits N c A D h K ≤ L+1) :
    Small L (column z j (rowSpec (expandedRead r x y f g) j)) := by
  obtain ⟨hs, _, _, ht, hv, _⟩ := read_width (A := A) (D := D) (h := h)
    hN hd hr le_rfl le_rfl hj
  have hread (t : Term d j) := read_bound hx hy hf hg t
  have hq (t : Term d j) := factor_bound (zTerm_bound _) hz t
  rw [column_spec]
  constructor
  · intro v hv'
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv'
    exact ⟨(hread t).trans (by omega), (hq t).trans (by omega)⟩
  · apply le_trans (b := assemblyBound d A (N^h) (N^h) r.card j) _ (by omega)
    unfold mass
    rw [List.map_map]
    have hm := List.sum_le_length_nsmul
      ((terms d j).map (fun t => (expandedRead r x y f g j t * factor zTerm z t).natAbs))
      (readBound A (N^h) (N^h) r.card j * atomBound A^j) (by
        intro a ha
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (hread t) (hq t))
    simpa only [List.length_map, terms_length, smul_eq_mul, assemblyBound,
      Function.comp_def] using hm

theorem columns_small {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f : α → ℤ} {g : β → ℤ}
    (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hr : r.card ≤ N^2)
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hz : ∀ l, (z l).natAbs ≤ A)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ N^h) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ N^h)
    (hj : J ≤ 2*K) (hL : 2^magnitudeBits N c A D h K ≤ L+1) :
    ∀ u ∈ columns J z (rowsSpec J (expandedRead r x y f g)), Small L u := by
  intro u hu
  obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hu
  have hj'' := List.mem_range.mp hj'
  simp only [rowsSpec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj'', Option.map_some, Option.getD_some]
  exact column_small hN hd hr hx hy hz hf hg (by omega) hL

theorem Has.lookup {xs : List ℤ} (ht : Has m a xs) (hj : j < xs.length) :
    m (a+j) = Word3.Zero.lookup xs j := by
  induction xs generalizing j a with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := ht
    cases j with
    | zero => exact hx
    | succ j =>
      rw [show a+j.succ = a+1+j by omega]
      simpa [Word3.Zero.lookup, List.getD_eq_getElem?_getD] using
        ih hxs (Nat.lt_of_succ_lt_succ hj)

theorem ready_of_packet {z : Digits d} {u v w : Rows} {B : ℕ} (hB : m base = (B : ℤ))
    (ht : Has m (units base) ((packet K z u v w).map total)) :
    Ready base B K m (Word3.Zero.lookup (table (2*K) z u))
      (Word3.Zero.lookup (table K z v)) (Word3.Zero.lookup (table K z w)) := by
  simp only [packet, List.map_append, columns_total] at ht
  obtain ⟨hu, hvw⟩ := ht.split
  rw [table_length, ← Nat.add_assoc] at hvw
  obtain ⟨hv, hw⟩ := hvw.split
  rw [table_length, ← Nat.add_assoc] at hw
  exact ⟨hB, fun l hl => hu.lookup (by rw [table_length]; omega),
    fun l hl => hv.lookup (by rw [table_length]; omega),
    fun l hl => hw.lookup (by rw [table_length]; omega)⟩

end Word3.Zero.Low.Packet
