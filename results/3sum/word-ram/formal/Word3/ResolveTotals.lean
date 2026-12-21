import Word3.ResolveDirect

/-! Aggregate all disjoint parts for a carry, then all patterns.
    Every target keeps its original position until serialization. -/
set_option autoImplicit false
namespace Word3.Resolve
open Word3.Ram Carry Accounting Labels Witness Readback

variable {x : Instance} {p d h l b off n κ g : ℕ} [NeZero p]

def part (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c) (T : Tags p h l) :=
  (direct x b off q j T false).join ((direct x b off q j T true).join (highPart x b off q j T))

def combined (x : Instance) (b off : ℕ) (j : Fin x.c) (T : Pattern d → Tags p h l) :=
  Summary.merge (fun i : Fin (2^d) =>
    let q := (Numbering.patterns d).symm i
    part x b off q j (T q))

theorem part_sound (hx : Admissible x n κ g) (hb : 0 < b) (hs : 4*n^κ < b^(d+1))
    (q : Pattern d) (j : Fin x.c) (T : Tags p h l) :
    Sound x j (part x b (n^κ) q j T) :=
  (direct_sound hx hb hs).join ((direct_sound hx hb hs).join (high_sound hx hb hs))

theorem part_total (hx : Admissible x n κ g) (hb : 0 < b) (hs : 4*n^κ < b^(d+1))
    (q : Pattern d) (j : Fin x.c) (T : Tags p h l)
    (hv : ∀ r ∈ pairsAll x, good b (n^κ) (x.C j) q r → pass T (x.C j) r = true) :
    (part x b (n^κ) q j T).total = tally x b (n^κ) (x.C j) q (pairsAll x) := by
  have he : (highPart x b (n^κ) q j T).total =
      ∑ E, tally x b (n^κ) (x.C j) q (Labels.live x T (x.C j) E) :=
    Equiv.sum_comp (Numbering.labels p h).symm (fun E => tally x b (n^κ) (x.C j) q (Labels.live x T (x.C j) E))
  simp only [part,Summary.join,direct_read,Collision.read_eq hx hb hs j,he]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sum]
    exact assembled_eq (l:=layout x T) _ hv
  · simp only [Prod.snd_add,Prod.snd_sum]
    exact assembled_eq (l:=layout x T) _ hv

theorem combined_row (hx : Admissible x n κ g) (hb : 0 < b) (hs : 4*n^κ < b^(d+1))
    (j : Fin x.c) (T : Pattern d → Tags p h l)
    (hv : ∀ q, ∀ r ∈ pairsAll x, good b (n^κ) (x.C j) q r → pass (T q) (x.C j) r = true) :
    Select.row x j (combined x b (n^κ) j T).row := by
  apply Sound.row
  · exact Sound.merge (fun _ => part_sound hx hb hs _ _ _)
  have e : (combined x b (n^κ) j T).total =
      ∑ q, (part x b (n^κ) q j (T q)).total :=
    Equiv.sum_comp (Numbering.patterns d).symm (fun q => (part x b (n^κ) q j (T q)).total)
  rw [e]
  simp_rw [part_total hx hb hs _ j _ (hv _)]
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact (total_weight hx hb hs j _ _).trans (Grouped.position_count _ _)
  · rw [Prod.snd_sum]
    exact (total_weight hx hb hs j _ _).trans (Grouped.position_weight _ _)

end Word3.Resolve
