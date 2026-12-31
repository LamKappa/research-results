import RP.SF167.ReadBoard
namespace Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a c : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel
variable {s : ∀ i,Prices (D i)} {b : ∀ i,ListOf (D i)} {u v : ∀ i,Mask (D i)} {t : I → ℚ}


theorem Ready.finiteMean {A : Type} (l : List A) (f : I → A → ℚ)
    (h : ∀ a∈l,Ready m x (fun i => f i a)) :
    Ready m x (fun i => R67.average l (f i)) := by
  have ht : Ready m x (fun i => l.map (f i)) := by
    induction l with
    | nil => exact Ready.fixed _ _ ([]:List ℚ)
    | cons a l ih =>
      exact (h _ List.mem_cons_self).cons (ih fun u hu => h _ (List.mem_cons_of_mem _ hu))
  exact (ht.sum.div (Ready.fixed _ _ (l.length:ℚ))).change fun _ => (average_on ..).symm

namespace Public
variable (T : Price.Atlas) (hh : Public m x g P h)
include hh

theorem permitted (hs : CanCall m x s) :
    Judge m x (fun i => Pricing.announced (g i) (P i) (h i) (s i)) := by
  apply hh.labels.forAll
  intro J j y r u hu _
  have ht := (hh.via r).preferred hu
  have hc : Ready (m ∘ j) y (fun i => Price.cap (Pricing.priority
      (g (j i)) (P (j i)) (h (j i)) (u i))) :=
    ht.flag.ite (Ready.fixed _ _ R67.r) (Ready.fixed _ _ Price.R)
  exact ((Ready.fixed _ _ 0).ratLe (hs r _ hu)).and ((hs r _ hu).ratLe hc)

theorem batches (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (hs : CanCall m x s) (hd : Ready m x d) (hu : Ready m x u)
    (ha : ∀ i,Pricing.announced (g i) (P i) (h i) (s i)) :
    Ready m x (fun i => Parcel.across (g i) (P i) (h i) (d i)
      fun z => reply T (hp i) (ha i) z (u i)) := by
  unfold Parcel.across
  apply Ready.finiteMean
  intro n hn
  have he := hh.menus (Sweep.indexAt n)
  apply he.enum.pageMean
  intro J j y r q hq
  have hv := hh.via r
  exact hv.response T (fun t => hp (j t)) (hv.actual (he.point r q hq) (hd.via r) n)
    (fun t => (actual_list (hp _) (List.mem_range.mp hn) _ (List.get_mem _ (q t))).1)
    (hs.via r) (fun t => ha (j t)) (hu.via r)

theorem level (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (hs : CanCall m x s) (hd : Ready m x d) :
    CanCall m x (fun i => (spread (hp i) (d i)).panel.level (hp i) T (s i)) := by
  intro J j y r u hu
  have hv := hh.via r
  apply (hv.permitted (hs.via r)).branch
  · intro K k z e ha
    exact ((hv.via e).batches T (fun _ => hp _) (hs.via (r.comp e)) (hd.via (r.comp e))
      (hu.via e) ha).change fun _ => reply_exact ..
  intro K k z e hn
  exact (Ready.fixed _ _ (0:ℚ)).change fun i =>
    by dsimp only; rw [Pricing.Panel.level,dite_eq_right (hn i)]
end Public

end
end Tempo.Joint
