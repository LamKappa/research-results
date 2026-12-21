import Word3.ZeroRamEmitSize

/-!
Physical terminal interface for integer all-target 3SUM on the Word RAM.

The only supplied mathematical data are a target digit vector and three finite
arrays of raw bilinear readouts. No moment, support, target monomial, output
or witness is supplied. The machine generates the ordered terms, reads the target
digits, builds the three moment blocks, tests supports and returns both signed
channels. Upstream production of the raw readouts is a separate obligation.
-/

namespace Word3.Zero.Low.Emit

open Word3.Ram Packet Factor

variable {α β : Type*} {d p D K A N c h S L R b : ℕ} {I m : Store}

theorem process_run {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f a : α → ℤ} {g e : β → ℤ} {us vs ws : Rows}
    (hp : 2*D < p) (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hr : r.card ≤ N^2)
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hz : ∀ l, (z l).natAbs ≤ A)
    (he : ∀ i ∈ r, ∀ l, (discrepancy x y z i l).natAbs ≤ D)
    (hk : (r.image fun i => residues p (discrepancy x y z i)).card ≤ K)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ N^h) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ N^h)
    (ha : ∀ i ∈ r, (a i.1).natAbs ≤ N^h) (hb : ∀ i ∈ r, (e i.2).natAbs ≤ N^h)
    (hu : us = rowsSpec (2*K) (expandedRead r x y (fun _ => 1) (fun _ => 1)))
    (hv : vs = rowsSpec K (expandedRead r x y f g))
    (hw : ws = rowsSpec K (expandedRead r x y a e))
    (hin : Input b K z (us ++ (vs ++ ws)) m)
    (hs : footprint b d K ≤ S) (hsL : S ≤ L) (hl : N^degree b c A D h K ≤ L) :
    ∃ n t, Run I R S L (process b K D) m n t ∧
      t ≤ timeFactor b c D K * (N.log2+1)^(2*K) ∧
      n (output (head b K) K) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer f g i else 0) ∧
      n (output (head b K) K+1) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer a e i else 0) := by
  obtain ⟨_, _, hD, _, hmag, hcoeff, hpow⟩ := resources hN hd hl
  have hspec : aligned d (2*K) (degrees K) (us ++ (vs ++ ws)) ∧
      (tape (us ++ (vs ++ ws))).length = words d K ∧
      withCoeffs z (degrees K) (us ++ (vs ++ ws)) = packet K z us vs ws := by
    rw [hu, hv, hw]
    exact raw_spec K _ _ _
  obtain ⟨m₀, l, hgen, hl', hdim, hts⟩ := generate_run (I := I) (R := R)
    hin hs hsL hz hcoeff hpow hspec.1 hspec.2.1
  rw [hspec.2.2] at hts
  have hspace : space (head b K) d K ≤ S := by unfold footprint source at hs; omega
  obtain ⟨n, t, hrun, ht, h₁, h₂⟩ := consume_run (I := I) (R := R)
    hp hN hd hr hx hy hz he hk hf hg ha hb hu hv hw hdim hts hspace (hspace.trans hsL)
    hD (hmag.trans (Nat.le_succ L))
  exact ⟨n, _, .seq hgen hrun,
    (Nat.add_le_add_right (Nat.add_le_add hl' ht) 1).trans (time_bound hd _ _ _),
    h₁, h₂⟩

/-- Fixed-program, simultaneous answer/time/space/width statement. N denotes n+2.
    The preliminary input state is exactly the local interface, not the initial
    state of the entire three-list algorithm. Both output registers are overwritten. -/
theorem physical {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f a : α → ℤ} {g e : β → ℤ} {us vs ws : Rows}
    (hp : 2*D < p) (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hr : r.card ≤ N^2)
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hz : ∀ l, (z l).natAbs ≤ A)
    (he : ∀ i ∈ r, ∀ l, (discrepancy x y z i l).natAbs ≤ D)
    (hk : (r.image fun i => residues p (discrepancy x y z i)).card ≤ K)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ N^h) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ N^h)
    (ha : ∀ i ∈ r, (a i.1).natAbs ≤ N^h) (hb : ∀ i ∈ r, (e i.2).natAbs ≤ N^h)
    (hu : us = rowsSpec (2*K) (expandedRead r x y (fun _ => 1) (fun _ => 1)))
    (hv : vs = rowsSpec K (expandedRead r x y f g))
    (hw : ws = rowsSpec K (expandedRead r x y a e))
    (b : ℕ) (I : Store) (R : ℕ) :
    let L := N^degree b c A D h K
    let S := footprint b d K
    let m := initialRaw b K z (us ++ (vs ++ ws))
    (process b K D).size ≤ L ∧ S ≤ L ∧
    S ≤ spaceCoeff (head b K) c K * (N.log2+1)^(2*K) + 2 + c*(N.log2+1) ∧
    Fits L m ∧ ∃ n t, Run I R S L (process b K D) m n t ∧ Fits L n ∧
      t ≤ timeFactor b c D K * (N.log2+1)^(2*K) ∧
      n (output (head b K) K) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer f g i else 0) ∧
      n (output (head b K) K+1) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer a e i else 0) := by
  let L := N^degree b c A D h K
  obtain ⟨hcode, hs, _, _, hmag, hcoeff, _⟩ := resources (b := b) (K := K) (A := A)
    (D := D) (h := h) hN hd (le_refl L)
  have hsize : (tape (us ++ (vs ++ ws))).length = words d K := by
    rw [hu, hv, hw]
    exact (raw_spec (x := z) K _ _ _).2.1
  have hone : 1 ≤ N^h := Nat.one_le_pow _ _ (by omega)
  have hdata : ∀ u ∈ us ++ (vs ++ ws), ∀ q ∈ u, q.natAbs ≤ L := by
    intro u hmem
    rw [hu, hv, hw, List.mem_append, List.mem_append] at hmem
    rcases hmem with hmem | hmem | hmem
    · exact rows_fit hN hd hr hx hy (fun _ _ => hone) (fun _ _ => hone) le_rfl hmag u hmem
    · exact rows_fit hN hd hr hx hy hf hg (by omega) hmag u hmem
    · exact rows_fit hN hd hr hx hy ha hb (by omega) hmag u hmem
  have hfit := initialRaw_fits hs hsize hz hcoeff hdata
  obtain ⟨n, t, hrun, ht, h₁, h₂⟩ := process_run (I := I) (R := R)
    hp hN hd hr hx hy hz he hk hf hg ha hb hu hv hw
    (initialRaw_input hsize b z) le_rfl hs (le_refl L)
  exact ⟨hcode, hs, footprint_bound hd _ _, hfit, n, t, hrun, hrun.safe hfit, ht, h₁, h₂⟩

/-- Source-side interface. One physical traversal writes one signed source
    coefficient per ordered term, in exactly the order required by the raw rows.
    The caller retains the high digit table and may reuse an interleaved layout. -/
theorem source_run (side : Side) {j data start H acc : ℕ} {x : Digits d}
    (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hj : j ≤ 2*K)
    (hx : ∀ i, (x i).natAbs ≤ A) (hw : (m acc).natAbs ≤ N^h)
    (hi : Environment b data x m) (hp : m (b+4) = (start : ℤ))
    (hb : b+4 < acc) (hacc : acc+4*j+2 ≤ H) (hstart : H ≤ start)
    (hsep : start+2*(6*d)^j ≤ data) (hs : data+d ≤ S) (hsL : S ≤ L)
    (hl : N^degree b c A D h K ≤ L) :
    ∃ n t, Run I R S L (produce side b acc j) m n t ∧
      t ≤ (33+80*j)*(6*c+1)^j * (N.log2+1)^j ∧
      Change b acc H start ((terms d j).map (assign (component side) x (m acc))) m n ∧
      Environment b data x n := by
  obtain ⟨_, _, _, _, hmag, hcoeff, _⟩ := resources hN hd hl
  obtain ⟨_, hbound, _, _, _, _⟩ := read_width (A := A) (D := D) (h := h)
    hN hd (Nat.zero_le _) le_rfl le_rfl hj
  have hcap : (m acc).natAbs * atomBound A ^ j ≤ L :=
    (Nat.mul_le_mul_right _ hw).trans (hbound.le.trans hmag)
  have hreg : Region b H data S L A x := ⟨hs, hsL, hx, hcoeff⟩
  have hsep' : start+2*(values side x (m acc) j).length ≤ data := by
    rwa [values_length]
  obtain ⟨n, t, hrun, ht, hchange⟩ := produce_run (I := I) (R := R) side hreg hb hacc
    m start hi hp hstart hsep' hcap
  refine ⟨n, t, hrun, ?_, ?_, hchange.environment hi hb hstart hsep'⟩
  · have hs' := ht.trans (steps_bound _ _)
    rw [Nat.mul_assoc]
    exact hs'.trans (Nat.mul_le_mul_left _ (growth_bound _ _ (by omega) hd))
  · have hassign : assign (j := j) (component side) x (m acc) =
        fun t => m acc * factor (component side) x t := by
      funext t
      simp only [assign, evalFactor_eq]
    rw [hassign]
    exact hchange

end Word3.Zero.Low.Emit
