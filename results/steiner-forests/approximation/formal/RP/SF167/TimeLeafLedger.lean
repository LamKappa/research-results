import RP.SF167.TimeLeafPrices
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

open R67.ForestDP Wood
variable {ns : ∀ i,List (Leaf (V i) (E i))} {z : ∀ i,Leaf (V i) (E i)}
    {fp : ∀ i,ForestDP.Input (V i) (E i) ℚ} {vs : ∀ i,List (V i)}
    {s : ∀ i,V i → V i} {other : ∀ i,List (E i)}


namespace PeelTime
variable (h₀ : PeelTime m x fp)
include h₀

omit [(i : I) → DecidableEq (E i)] in
theorem prior (hq : Ready m x q) (hl : Ready m x ns) :
    Ready m x (fun i => Wood.prior (fp i) (q i) (ns i)) := by
  obtain ⟨u,hu,hb⟩ := h₀.chart
  obtain ⟨v,hv,hf⟩ := hq.chart
  let d := fun i => (u i).combine (v i)
  let c := fun i => (d i).grow (2*(ns i).reverse.length)
  have ht : Small (fun i => m.size (x i)) (fun i => (c i).bits) :=
    (hu.add hv).add ((Small.const _ 2).mul ((Small.const _ 2).mul hl.reverse.lengthBound))
  have hm := Capped.table h₀.vertices (Capped.table h₀.vertices (Capped.chart ht))
  have he := hm.tame (l:=fun i => (ns i).reverse) (v:=q) (f:=fun i => Wood.forward (fp i))
    (by
      intro i t hs a b
      have hg : ∀ e x y,(d i).accepts m ((fp i).pairCost e x y) := fun e x y =>
        (hb i e x y).lift1 _
      have hh : ∀ x y,(d i).accepts m (q i x y) := fun x y => (hf i x y).lift2 _
      exact (table_range hg hh t a b).weaken (Nat.mul_le_mul_left _ hs.length_le))
  exact (hl.reverse.induct hq he (fun r _ _ hz h _ => (h₀.via r).forward h hz)).change
    fun _ => List.foldr_reverse

omit [(i : I) → DecidableEq (E i)] in
theorem solve (hq : Ready m x q) (hl : Ready m x ns) :
    Ready m x (fun i => keyedSolve (fp i) (ns i) (q i)) := by
  have ht : Ready m x (fun i => Wood.rows (fp i) (q i) (ns i)) :=
    hl.breaks.map _ fun r _ hz _ => hz.proj2.proj1.zip
      ((h₀.via r).prior (hq.via r) hz.proj1)
  have hu := h₀.terminal (h₀.prior hq hl)
  have hv := h₀.vertices
  have hb := (Capped.table hv (Capped.uni hv)).tame
    (l:=fun i => Wood.rows (fp i) (q i) (ns i))
    (v:=fun i => Wood.terminal (fp i) (Wood.prior (fp i) (q i) (ns i)))
    (f:=fun i => Wood.recover (fp i)) (fun _ _ _ _ => trivial)
  exact (ht.induct hu hb fun r _ _ hz hs _ =>
    (h₀.via r).recover hz.proj2 hz.proj1 hs).change fun i =>
      peel_eq (h₀.valid i) _ _
end PeelTime
end Tempo
