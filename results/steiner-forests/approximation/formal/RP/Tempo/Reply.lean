import RP.Tempo.Market
namespace Tempo
open Finset R85
variable {I A : Type} {B : I → Type} {m : Scale} {x : I → Word}

theorem Ready.fixedAverage (l : List A) (f : I → A → ℚ)
    (h : ∀ a,Ready m x (fun i => f i a)) :
    Ready m x (fun i => R85.average l (f i)) := by
  apply ((Ready.fixedMap l f h).sum.div (Ready.fixed _ _ (l.length:ℚ))).change
  intro i
  rw [R85.average,Net.sum_get]

theorem Ready.pageMean {l : ∀ i,List (B i)}
    (h : Ready m x (fun i => List.finRange (l i).length)) (f : ∀ i,B i → ℚ)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ t,Fin (l (j t)).length,Ready m y a →
      Ready m y (fun i => f (j i) ((l (j i)).get (a i)))) :
    Ready m x (fun i => R85.average (l i) (f i)) := by
  have ht : Ready m x (fun i => (univ:Finset (Fin (l i).length))) :=
    h.toSet.change fun _ => by ext;simp
  exact (ht.setSum _ fun r a ha _ => body r a ha).div
    (h.length.coe.change fun _ => by rw [List.length_finRange])
end Tempo
namespace Tempo
open QCode Finset R85
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R85.Parcel
namespace Public
variable {s : ∀ i,Prices (D i)} {b : ∀ i,ListOf (D i)} {u : ∀ i,Mask (D i)}

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem namesAvailable [∀ i,Nonempty (D i)] (hg : Given m x g) :
    Ready m x (fun i => Parcel.first (D i)) :=
  hg.names.serial.head fun _ => fun he => Finset.univ_nonempty.ne_empty (serial_eq_nil.mp he)

theorem offered (hh : Public m x g P h) (hb : MenuWord m x b) (hs : CanCall m x s) :
    Priced m x (fun i => viewed (g i) (P i) (h i) (s i) (b i)) := by
  refine ⟨hh.labels,hb.openRows,?_,hs,?_,?_⟩
  · intro J j y r a v ha hv
    have ht := (hb.packet r a ha).contents
    have hc := ht.anyOf (fun i d => v i d ≠ 0)
      fun ⦃_ _ _⦄ q _ hd _ => ((hh.graph.names.via (r.comp q)).readTable (hv.via q) hd).ne (Ready.fixed _ _ 0)
    exact hc.iff fun i => decide_eq_true_iff.symm
  · intro J j y r a ha
    exact (hh.via r).exposure ha
  intro J j y r a ha
  exact (hh.via r).fraction ha

theorem price (hh : Public m x g P h) (hb : MenuWord m x b) (hs : CanCall m x s)
    (hu : Ready m x u) :
    Ready m x (fun i => rate (g i) (P i) (h i) (s i) (b i) (u i)) :=
  (hh.offered hb hs).answer hu

theorem per_level (hh : Public m x g P h) (hs : CanCall m x s)
    (hu : Ready m x u) (hd : Ready m x d) (j : ℕ) :
    Ready m x (fun i => average (sheets (g i) (P i) (h i) (R85.Sweep.indexAt j))
     fun z => rate (g i) (P i) (h i) (s i) (realList (g i) (P i) (h i) j (d i) z) (u i)) := by
  have ht := hh.menus (R85.Sweep.indexAt j)
  apply ht.enum.pageMean
  intro K k w q a ha
  have hz := ht.point q a ha
  have hv := hh.via q
  exact hv.price (hv.actual hz (hd.via q) j) (hs.via q) (hu.via q)

theorem direction (hh : Public m x g P h) (hs : CanCall m x s)
    (hd : Ready m x d) :
    CanCall m x (fun i => Parcel.direction (g i) (P i) (h i) (d i) (s i)) := by
  intro J j y r a ha
  simp only [Parcel.direction,Parcel.across]
  apply Ready.fixedAverage (List.range R85.Sweep.visits)
  intro n
  exact (hh.via r).per_level (hs.via r) ha (hd.via r) n
end Public
end Tempo
