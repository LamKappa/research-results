import Word3.ZeroPhysical
import Word3.Cell

/-!
Specialization to the actual signed position model. The cell is a subset of
distinct source key pairs. Equal-valued positions are represented by grouped
weights. The residue cap applies to this one cell on this carry. The input
tables are the actual corrected bilinear rows required by Word3.Cell.
-/

namespace Word3.Zero.C5

open Word3.Ram Word3.Carry Word3.Grouped Word3.Accounting Word3.Cell Low.Emit

variable {x : Instance} {b p d K h n κ c : ℕ}

theorem grouped_bound {l : ℕ} {v f : Fin l → ℤ} (hl : l ≤ n)
    (hf : ∀ i, (f i).natAbs ≤ (n+2)^h) (a : ℤ) :
    (mass v f a).natAbs ≤ (n+2)^(h+1) := by
  have hsum : (mass v f a).natAbs ≤ (Finset.univ : Finset (Fin l)).card * (n+2)^h := by
    apply sum_bound
    intro i _
    split
    · exact hf _
    · exact Nat.zero_le _
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  rw [Nat.pow_succ']
  exact hsum.trans (Nat.mul_le_mul_right _ (by omega))

theorem channel_bound {l : ℕ} (v : Fin l → ℤ) (hl : l ≤ n) (a : ℤ) :
    (channel v a).natAbs ≤ (n+2)^(h+1) :=
  grouped_bound hl (fun _ => Nat.one_le_pow _ _ (by omega)) _

theorem pair_bound (hx : Admissible x n κ h) {r : Finset Pair} (hr : r ⊆ pairsAll x) :
    r.card ≤ (n+2)^2 := by
  apply (Finset.card_le_card hr).trans
  rw [pairsAll, Finset.card_product, Nat.pow_two]
  exact Nat.mul_le_mul ((card_keys _).trans (hx.lengthA.trans (by omega)))
    ((card_keys _).trans (hx.lengthB.trans (by omega)))

theorem src_bound (hb : 0 < b) (m : ℕ) (a : ℤ) (i : Fin (d+1)) :
    (src d b m a i).natAbs ≤ 2*b-1 := by
  rw [src, Int.natAbs_natCast]
  have := digit_lt hb (shifted m a) i.val
  omega

theorem tgt_bound (hb : 0 < b) (m : ℕ) (z : ℤ) (q : Pattern d) (i : Fin (d+1)) :
    (tgt b m z q i).natAbs ≤ 2*b-1 := by
  have hx := digit_lt hb (shifted (2*m) z) i.val
  have hy := Nat.mul_le_mul_left b (atPos_le q (i.val+1))
  have hz := atPos_le q i.val
  rw [Nat.mul_one] at hy
  rw [tgt, ← Int.natCast_mul]
  omega

def originalCell (x : Instance) (n κ b : ℕ) (q : Pattern d) (k : Fin x.c)
    (r : Finset Pair) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) : ℤ :=
  ∑ i, ∑ j, if (x.A i, x.B j) ∈ r ∧ x.A i + x.B j = x.C k ∧
      q = pattern d b (shifted (n^κ) (x.A i)) (shifted (n^κ) (x.B j))
    then f i * g j else 0

theorem accepted_eq_positions (hx : Admissible x n κ h) (hb : 0 < b)
    (hs : 4*n^κ < b^(d+1)) (q : Pattern d) (k : Fin x.c) {r : Finset Pair}
    (hr : r ⊆ pairsAll x) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) :
    accepted b (n^κ) (x.C k) q r (pairWeight x f g) =
      originalCell x n κ b q k r f g := by
  let F (a a' : ℤ) : ℤ :=
    if (a,a') ∈ r ∧ good b (n^κ) (x.C k) q (a,a') then 1 else 0
  calc
    _ = ∑ a ∈ r, mass x.A f a.1 * mass x.B g a.2 * F a.1 a.2 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [F, ha, mul_ite, pairWeight]
    _ = ∑ a ∈ pairsAll x, mass x.A f a.1 * mass x.B g a.2 * F a.1 a.2 := by
      apply Finset.sum_subset hr
      intro a _ ha
      simp [F, ha]
    _ = ∑ a ∈ keys x.A, mass x.A f a * ∑ e ∈ keys x.B, mass x.B g e * F a e := by
      rw [pairsAll, Finset.sum_product]
      simp [Finset.mul_sum, mul_assoc]
    _ = ∑ i, f i * ∑ e ∈ keys x.B, mass x.B g e * F (x.A i) e :=
      mass_sum _ _ (fun a => ∑ e ∈ keys x.B, mass x.B g e * F a e)
    _ = _ := by
      simp only [mass_sum, originalCell, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [F, good, signed_iff hb hs (hx.valuesA i) (hx.valuesB j) (hx.valuesC k),
        mul_ite]

/-- Positive first channel is equivalent to existence of an original position
    pair in this cell and carry. No condition on the second channel is used. -/
theorem exists_iff (x : Instance) (n κ b : ℕ) (q : Pattern d) (k : Fin x.c)
    (r : Finset Pair) :
    0 < originalCell x n κ b q k r (fun _ => 1) (fun _ => 1) ↔
      ∃ i j, (x.A i, x.B j) ∈ r ∧ x.A i+x.B j = x.C k ∧
        q = pattern d b (shifted (n^κ) (x.A i)) (shifted (n^κ) (x.B j)) := by
  constructor
  · intro h
    by_contra hn
    have hz : originalCell x n κ b q k r (fun _ => 1) (fun _ => 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right (fun he => hn ⟨i, j, he⟩)
    exact (ne_of_gt h) hz
  · rintro ⟨i, j, hi⟩
    apply Finset.sum_pos'
    · intro u _
      apply Finset.sum_nonneg
      intro v _
      split <;> simp
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      apply Finset.sum_pos'
      · intro v _
        split <;> simp
      · exact ⟨j, Finset.mem_univ _, by simp [hi]⟩

/-- The physical terminal block for one retained cell on one chosen carry and
    target. The input row equations and the residue-vector cap are obligations of
    the earlier stages. This block computes the two channels and a positive-count
    criterion. It does not return witness indices. -/
theorem retained_cell (hx : Admissible x n κ h) (hb : 0 < b) (hp : 4*b < p)
    (hs : 4*n^κ < b^(d+1)) (hd : d+1 ≤ c*((n+2).log2+1))
    (k : Fin x.c) (q : Pattern d) {r : Finset Pair} (hr : r ⊆ pairsAll x)
    (cap : (r.image fun i => residues p (err b (n^κ) (x.C k) q i)).card ≤ K)
    (u : Tables) (ht : u = Cell.required x d b (n^κ) K r)
    (o : ℕ) (I : Store) (R : ℕ) :
    let D := 2*b-1
    let L := (n+2)^degree o c D D (h+1) K
    let S := footprint o (d+1) K
    let initial := initialRaw o K (tgt b (n^κ) (x.C k) q) (u.unit ++ (u.count ++ u.signed))
    let dst := Low.output (head o K) K
    (process o K D).size ≤ L ∧ S ≤ L ∧
    S ≤ Low.Packet.spaceCoeff (head o K) c K * ((n+2).log2+1)^(2*K) +
      2 + c*((n+2).log2+1) ∧ Fits L initial ∧
    ∃ final t, Run I R S L (process o K D) initial final t ∧ Fits L final ∧
      t ≤ timeFactor o c D K * ((n+2).log2+1)^(2*K) ∧
      final dst = originalCell x n κ b q k r (fun _ => 1) (fun _ => 1) ∧
      final (dst+1) = originalCell x n κ b q k r x.f x.g ∧
      (0 < final dst ↔ ∃ i j, (x.A i, x.B j) ∈ r ∧ x.A i+x.B j = x.C k ∧
        q = pattern d b (shifted (n^κ) (x.A i)) (shifted (n^κ) (x.B j))) := by
  subst u
  have hsrc : ∀ a l, (src d b (n^κ) a l).natAbs ≤ 2*b-1 := fun a => src_bound hb _ a
  have hc : 2*(2*b-1) < p := by omega
  have hN : 2 ≤ n+2 := by omega
  have hh := physical (A := 2*b-1) (D := 2*b-1) (h := h+1) (d := d+1)
    (x := src d b (n^κ)) (y := src d b (n^κ)) (z := tgt b (n^κ) (x.C k) q)
    (f := channel x.A) (g := channel x.B) (a := mass x.A x.f) (e := mass x.B x.g)
    hc hN hd (pair_bound hx hr) (fun i _ => hsrc i.1) (fun i _ => hsrc i.2)
    (tgt_bound hb _ _ _) (fun i _ => err_bound hb _ _ _) cap
    (fun i _ => channel_bound _ hx.lengthA _) (fun i _ => channel_bound _ hx.lengthB _)
    (fun i _ => grouped_bound hx.lengthA hx.weightsA _)
    (fun i _ => grouped_bound hx.lengthB hx.weightsB _) rfl rfl rfl o I R
  obtain ⟨hcode, hfits, hspace, hinit, final, t, hrun, hsafe, htime, hcount, hweight⟩ := hh
  let dst := Low.output (head o K) K
  have heq (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) :
      (∑ i ∈ r, if residues p (err b (n^κ) (x.C k) q i) = 0
        then outer (mass x.A f) (mass x.B g) i else 0) =
      originalCell x n κ b q k r f g := by
    rw [← accepted_eq_positions hx hb hs q k hr]
    simp only [accepted, good_iff hb hp]
    rfl
  have hcount' : final dst = originalCell x n κ b q k r (fun _ => 1) (fun _ => 1) :=
    hcount.trans (heq _ _)
  have hweight' : final (dst+1) = originalCell x n κ b q k r x.f x.g :=
    hweight.trans (heq _ _)
  exact ⟨hcode, hfits, hspace, hinit, final, t, hrun, hsafe, htime, hcount', hweight',
    by rw [hcount']; exact exists_iff _ _ _ _ _ _ _⟩

end Word3.Zero.C5
