import Word3.RankThreshold

/-!
Projection subproblem used by the Word RAM instruction tree. In the notation below d+1 is the
digit dimension, h is the high row count, l is the D row count, and t is
the remaining tail length. The signed input weight-size coefficient is g.
-/

namespace Word3.Rank

theorem signed_terminal {p d b κ n g k h l t X q ell : ℕ} [Fact p.Prime]
    {E : Type} {x : Instance} (hx : Admissible x n κ g)
    (hκ : 0 < κ) (hn : 1 < n) (hb : 2 ≤ b) (hp : 4*b < p)
    (hd : b^d ≤ 4*n^κ) (hd' : 4*n^κ < b^(d+1)) (hdim : Dimensions p n h l t X q)
    (hk : 3*q ≤ k) (hlarge : digitThreshold κ k ≤ n)
    {S : Carry.Pattern d → Returns E p (d+1) ell} (hs : ∀ u, (S u).Valid)
    (u : Carry.Pattern d) (j : Fin x.c) (e : Dig p h) :
    ((Labels.live x (selectedTags p x b (n^κ) k h l t S u) (x.C j) e).image
      fun r => Word3.Zero.residues p (Cell.err b (n^κ) (x.C j) u r)).card ≤ 2*p^k :=
  selected_support hx (by omega) (by omega) hd' (by have := hdim.positive; omega) hs
    (hdim.threshold hn hk hκ hb hd hlarge) u j e

end Word3.Rank
