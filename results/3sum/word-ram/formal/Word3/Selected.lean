import Word3.RankTerminal
import Word3.ZeroFrame
import Word3.Select
import Word3.Output

/-! Combine the score-driven row choices with the physical terminal.
No hypothesis bounding the number of true solutions or the number of
distinct scores is exposed to callers. Corrected readout arrays are an
input to this subroutine. Their generation is a separate program. -/
namespace Word3.Selected
open Rank Accounting Labels Carry Readback Witness Word3.Zero.C5 Word3.Zero.Low.Emit
open Ram
variable {p d b κ n g k h l t X q ell c o : ℕ} [Fact p.Prime]
  {E : Type} {x : Instance} {S : Pattern d → Returns E p (d+1) ell}

structure Large (p d b κ n g k h l t X q : ℕ) (x : Instance) : Prop where
  instanceOk : Admissible x n κ g
  degree : 0 < κ
  size : 1 < n
  base : 2 ≤ b
  prime : 4*b < p
  small : b^d ≤ 4*n^κ
  big : 4*n^κ < b^(d+1)
  dims : Dimensions p n h l t X q
  order : 3*q ≤ k
  large : digitThreshold κ k ≤ n

def part (x : Instance) (p : ℕ) [Fact p.Prime] (b m k h l t : ℕ)
    (S : Pattern d → Returns E p (d+1) ell) (u : Pattern d) (j : Fin x.c) (e : Dig p h) :=
  live x (selectedTags p x b m k h l t S u) (x.C j) e

def readouts (x : Instance) (p : ℕ) [Fact p.Prime] (b m k h l t : ℕ)
    (S : Pattern d → Returns E p (d+1) ell) (u : Pattern d) (j : Fin x.c) (e : Dig p h) :=
  Cell.required x d b m (2*p^k) (part x p b m k h l t S u j e)

theorem cell_run (ok : Large p d b κ n g k h l t X q x) (hs : ∀ u, (S u).Valid)
    (hd : d+1 ≤ c*((n+2).log2+1)) (u : Pattern d) (j : Fin x.c) (e : Dig p h)
    (U : Cell.Tables) (hu : U = readouts x p b (n^κ) k h l t S u j e)
    {D : Device} {m : Store}
    (hi : Input o (2*p^k) (Cell.tgt b (n^κ) (x.C j) u) (U.unit ++ (U.count ++ U.signed)) m)
    (space : footprint o (d+1) (2*p^k) ≤ D.words)
    (width : (n+2)^degree o c (2*b-1) (2*b-1) (g+1) (2*p^k) ≤ D.limit) :
    let K := 2*p^k
    let dest := Word3.Zero.Low.output (head o K) K
    let r := part x p b (n^κ) k h l t S u j e
    Achieves D (process o K (2*b-1)) m (timeFactor o c (2*b-1) K * ((n+2).log2+1)^(2*K))
      fun out =>
      (out dest,out (dest+1)) = tally x b (n^κ) (x.C j) u r ∧
      (0 < out dest ↔ ∃ i j', (x.A i,x.B j') ∈ r ∧ x.A i+x.B j' = x.C j ∧
        u = pattern d b (shifted (n^κ) (x.A i)) (shifted (n^κ) (x.B j'))) ∧
      (∀ i ≥ footprint o (d+1) K, out i = m i) := by
  intro K dest r
  have cap := signed_terminal ok.instanceOk ok.degree ok.size ok.base ok.prime
    ok.small ok.big ok.dims ok.order ok.large hs u j e
  have sub : r ⊆ pairsAll x :=
    fun _ hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
  have hb := Nat.lt_of_lt_of_le (by decide : 0 < 2) ok.base
  obtain ⟨f,z,H,T,C,W,V,F⟩ := retained_run (I := D.input) (R := D.length)
    ok.instanceOk hb ok.prime ok.big hd j u sub cap U hu hi space width
  refine ⟨f,z,H,T,?_,V,F⟩
  rw [← accepted_eq_positions ok.instanceOk hb ok.big u j sub] at C W
  exact Prod.ext C W

end Word3.Selected
