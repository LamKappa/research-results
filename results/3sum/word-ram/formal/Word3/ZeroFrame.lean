import Word3.ZeroCell

/-!
Compositional version. The input is a low-memory window in an arbitrary
ambient store. All pre-existing data at or above the footprint are preserved.
The caller may choose zero as the fixed base. This theorem covers the
terminal call with preexisting readouts, not filling those readouts.
-/

namespace Word3.Zero.C5

open Word3.Ram Word3.Carry Word3.Grouped Word3.Accounting Word3.Cell Low.Emit

variable {x : Instance} {b p d K h n κ c o S L R : ℕ} {m I : Store}

theorem retained_run (hx : Admissible x n κ h) (hb : 0 < b) (hp : 4*b < p)
    (hs : 4*n^κ < b^(d+1)) (hd : d+1 ≤ c*((n+2).log2+1))
    (k : Fin x.c) (q : Pattern d) {r : Finset Pair} (hr : r ⊆ pairsAll x)
    (cap : (r.image fun i => residues p (err b (n^κ) (x.C k) q i)).card ≤ K)
    (u : Tables) (ht : u = Cell.required x d b (n^κ) K r)
    (hi : Input o K (tgt b (n^κ) (x.C k) q) (u.unit ++ (u.count ++ u.signed)) m)
    (hspace : footprint o (d+1) K ≤ S)
    (hwidth : (n+2)^degree o c (2*b-1) (2*b-1) (h+1) K ≤ L) :
    let dst := Low.output (head o K) K
    ∃ final t, Run I R S L (process o K (2*b-1)) m final t ∧
      t ≤ timeFactor o c (2*b-1) K * ((n+2).log2+1)^(2*K) ∧
      final dst = originalCell x n κ b q k r (fun _ => 1) (fun _ => 1) ∧
      final (dst+1) = originalCell x n κ b q k r x.f x.g ∧
      (0 < final dst ↔ ∃ i j, (x.A i, x.B j) ∈ r ∧ x.A i+x.B j = x.C k ∧
        q = pattern d b (shifted (n^κ) (x.A i)) (shifted (n^κ) (x.B j))) ∧
      ∀ i ≥ footprint o (d+1) K, final i = m i := by
  subst u
  have hsrc : ∀ a l, (src d b (n^κ) a l).natAbs ≤ 2*b-1 := fun a => src_bound hb _ a
  have hc : 2*(2*b-1) < p := by omega
  have hN : 2 ≤ n+2 := by omega
  have hcap := (resources hN hd hwidth).2.1
  obtain ⟨final, t, hrun, htime, hcount, hweight⟩ := process_run (I := I) (R := R)
    (A := 2*b-1) (D := 2*b-1) (h := h+1) (d := d+1)
    (x := src d b (n^κ)) (y := src d b (n^κ)) (z := tgt b (n^κ) (x.C k) q)
    (f := channel x.A) (g := channel x.B) (a := mass x.A x.f) (e := mass x.B x.g)
    hc hN hd (pair_bound hx hr) (fun i _ => hsrc i.1) (fun i _ => hsrc i.2)
    (tgt_bound hb _ _ _) (fun i _ => err_bound hb _ _ _) cap
    (fun i _ => channel_bound _ hx.lengthA _) (fun i _ => channel_bound _ hx.lengthB _)
    (fun i _ => grouped_bound hx.lengthA hx.weightsA _)
    (fun i _ => grouped_bound hx.lengthB hx.weightsB _) rfl rfl rfl hi le_rfl hcap hwidth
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
  exact ⟨final, t, Low.Factor.expand_space hrun hspace, htime, hcount', hweight',
    by rw [hcount']; exact exists_iff _ _ _ _ _ _ _, fun _ hii => hrun.outside hii⟩

end Word3.Zero.C5
