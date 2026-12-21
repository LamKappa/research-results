import Word3.ZeroRamFetch
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Exact row-fold and packet-loop costs. Prepending the length distinguishes
an empty row from an absent row. Both zero and nonzero row lengths are handled
by the same loop. A word bound on the sum of absolute products protects all
signed partial sums, regardless of cancellation.
-/

namespace Word3.Zero.Low.Packet

open Word3.Ram

abbrev Row := List (ℤ × ℤ)

def data (xs : Row) := xs.flatMap fun v => [v.1, v.2]

def serialize (rs : List Row) := rs.flatMap fun xs => (xs.length : ℤ) :: data xs

def total (xs : Row) : ℤ := (xs.map (fun v => v.1 * v.2)).sum

def mass (xs : Row) : ℕ := (xs.map (fun v => (v.1 * v.2).natAbs)).sum

def entries (rs : List Row) : ℕ := (rs.map List.length).sum

def Small (L : ℕ) (xs : Row) : Prop :=
  (∀ v ∈ xs, v.1.natAbs ≤ L ∧ v.2.natAbs ≤ L) ∧ mass xs ≤ L

def Has (m : Store) (a : ℕ) : List ℤ → Prop
  | [] => True
  | x :: xs => m a = x ∧ Has m (a+1) xs

def batch (p : ℕ) : ℕ → ℕ → Code
  | _, 0 => .skip
  | dest, n+1 => .seq (row p dest) (batch p (dest+1) n)

variable {I m n : Store} {r s L p a dest : ℕ} {xs ys : List ℤ}

theorem data_length (xs : Row) : (data xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.1 :: x.2 :: data xs).length = _
    simp only [List.length_cons, ih]
    omega

theorem serialize_cons (u : Row) (rs : List Row) :
    serialize (u :: rs) = (u.length : ℤ) :: (data u ++ serialize rs) := rfl

theorem serialize_length (rs : List Row) :
    (serialize rs).length = rs.length + 2*entries rs := by
  induction rs with
  | nil => rfl
  | cons u rs ih =>
    rw [serialize_cons, List.length_cons, List.length_append, data_length, ih]
    simp only [entries, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem Has.split (h : Has m a (xs ++ ys)) : Has m a xs ∧ Has m (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => exact ⟨trivial, h⟩
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := h
    obtain ⟨h₁, h₂⟩ := ih ht
    exact ⟨⟨hx,h₁⟩, by rw [List.length_cons, show a+(xs.length+1) = a+1+xs.length by omega]; exact h₂⟩

theorem Has.move (h : Has m a xs) (hf : ∀ i, a ≤ i → n i = m i) : Has n a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := h
    exact ⟨(hf _ (Nat.le_refl _)).trans hx, ih ht (fun i hi => hf i (by omega))⟩

theorem fold_run {u : Row}
    (hd : dest < p) (h₀ : p+5 ≤ a) (hs : a+2*u.length ≤ s) (hl : a+2*u.length ≤ L)
    (hc : Cursor p a u.length m) (ht : Has m a (data u))
    (hw : ∀ v ∈ u, v.1.natAbs ≤ L ∧ v.2.natAbs ≤ L)
    (hm : (m dest).natAbs + mass u ≤ L) :
    ∃ n, Run I r s L (.loop (p+2) (multiply p dest)) m n (122*u.length+3) ∧
      n p = ((a+2*u.length : ℕ) : ℤ) ∧ n dest = m dest + total u ∧ Frame p dest m n := by
  induction u generalizing a m with
  | nil =>
    refine ⟨m, .stop (by omega) hc.rem, ?_, ?_, ?_⟩
    · exact hc.ptr
    · simp [total]
    · intro; intros; rfl
  | cons v u ih =>
    obtain ⟨hx, hy, ht'⟩ := ht
    obtain ⟨hwx, hwy⟩ := hw v (by simp)
    have hmass : mass (v :: u) = (v.1*v.2).natAbs + mass u := rfl
    rw [hmass] at hm
    have ha := Int.natAbs_add_le (m dest) (v.1*v.2)
    simp only [List.length_cons] at hs hl
    obtain ⟨x, hr, hcx, hv, hf⟩ := multiply_run (I := I) (r := r)
      (s := s) (k := u.length) hd h₀ (by omega) (by omega) (by omega)
      hc hx hy hwx hwy (by omega) (by omega)
    have htxt : Has x (a+2) (data u) :=
      Has.move ht' (fun i hi => hf i (by omega) (.inr (by omega)))
    obtain ⟨n, ht'', hp, hn, hf'⟩ := ih (a := a+2) (m := x)
      (by omega) (by omega) (by omega) hcx htxt
      (fun z hz => hw z (List.mem_cons_of_mem _ hz)) (by rw [hv]; omega)
    have hmore : m (p+2) ≠ 0 := by rw [hc.rem, List.length_cons]; omega
    refine ⟨n, ?_, ?_, ?_, hf.trans hf'⟩
    · rw [List.length_cons, show 122*(u.length+1)+3 = 118+(122*u.length+3)+4 by omega]
      exact .next (by omega) hmore hr ht''
    · rw [List.length_cons, show a+2*(u.length+1) = a+2+2*u.length by omega]
      exact hp
    · rw [hn, hv, add_assoc]
      rfl

theorem row_run {u : Row}
    (hd : dest < p) (h₀ : p+5 ≤ a) (hs : a+1+2*u.length ≤ s)
    (hl : a+1+2*u.length ≤ L) (hc : m p = (a : ℤ))
    (ht : Has m a ((u.length : ℤ) :: data u)) (hu : Small L u) :
    ∃ n, Run I r s L (row p dest) m n (122*u.length+71) ∧
      n p = ((a+1+2*u.length : ℕ) : ℤ) ∧ n dest = total u ∧ Frame p dest m n := by
  obtain ⟨hsz, ht'⟩ := ht
  obtain ⟨x, hstart, hx, hv, hf⟩ := setup_run (I := I) (r := r) (s := s)
    (k := u.length) (L := L) hd h₀ (by omega) (by omega) (by omega) hc hsz
  have htxt : Has x (a+1) (data u) :=
    ht'.move (fun i hi => hf i (by omega) (.inr (by omega)))
  obtain ⟨n, hr, hp, hn, hf'⟩ := fold_run (I := I) (r := r) hd (by omega) hs hl hx htxt
    hu.1 (by simpa [hv] using hu.2)
  refine ⟨n, ?_, hp, by simpa [hv] using hn, hf.trans hf'⟩
  rw [show 122*u.length+71 = 67+(122*u.length+3)+1 by omega]
  exact .seq hstart hr

/-- Final store contains the signed dot product for every row in order. -/
theorem batch_run {rs : List Row}
    (hd : dest + rs.length ≤ p) (h₀ : p+5 ≤ a)
    (hs : a+(serialize rs).length ≤ s) (hl : a+(serialize rs).length ≤ L)
    (hc : m p = (a : ℤ)) (ht : Has m a (serialize rs)) (hu : ∀ u ∈ rs, Small L u) :
    ∃ n, Run I r s L (batch p dest rs.length) m n (122*entries rs + 72*rs.length + 1) ∧
      n p = ((a+(serialize rs).length : ℕ) : ℤ) ∧ Has n dest (rs.map total) ∧
      (∀ i, i < dest ∨ p+5 ≤ i → n i = m i) := by
  induction rs generalizing a m dest with
  | nil => exact ⟨m, .skip, hc, trivial, fun _ _ => rfl⟩
  | cons u rs ih =>
    have hv : Has m a (((u.length : ℤ) :: data u) ++ serialize rs) := ht
    obtain ⟨ht₁, ht₂⟩ := hv.split
    rw [List.length_cons, data_length, show a+(2*u.length+1) = a+1+2*u.length by omega] at ht₂
    simp only [serialize_cons, List.length_cons, List.length_append, data_length] at hs hl
    rw [List.length_cons] at hd
    obtain ⟨x, hr, hx, hxv, hf⟩ := row_run (r := r) (I := I) (s := s)
      (L := L) (dest := dest) (by omega) h₀ (by omega) (by omega) hc ht₁ (hu u (by simp))
    have ht' : Has x (a+1+2*u.length) (serialize rs) :=
      ht₂.move (fun i hi => hf i (by omega) (.inr (by omega)))
    obtain ⟨n, hr', hn, hv', hf'⟩ := ih (m := x) (a := a+1+2*u.length) (dest := dest+1)
      (by omega) (by omega) (by omega) (by omega) hx ht'
      (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    refine ⟨n, ?_, ?_, ⟨(hf' dest (.inl (by omega))).trans hxv, hv'⟩, ?_⟩
    · rw [List.length_cons, batch, show entries (u :: rs) = u.length + entries rs from rfl,
        show 122*(u.length+entries rs)+72*(rs.length+1)+1 =
          (122*u.length+71)+(122*entries rs+72*rs.length+1)+1 by omega]
      exact .seq hr hr'
    · rw [serialize_cons, List.length_cons, List.length_append, data_length,
        show a+(2*u.length+(serialize rs).length+1) =
          a+1+2*u.length+(serialize rs).length by omega]
      exact hn
    · intro i hi
      exact (hf' i (by omega)).trans (hf _ (by omega) (by omega))

end Word3.Zero.Low.Packet
