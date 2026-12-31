import RP.SF167.PriceQuery
/-! Reply -/
namespace Tempo.Joint
open Finset R67
variable {I A : Type} {B : I → Type} {m : I → Scale} {x : I → Word}

theorem Ready.fixedAverage (l : List A) (f : I → A → ℚ)
    (h : ∀ a,Ready m x (fun i => f i a)) :
    Ready m x (fun i => R67.average l (f i)) := by
  apply ((Ready.fixedMap l f h).sum.div (Ready.fixed _ _ (l.length:ℚ))).change
  intro i
  rw [R67.average,Net.sum_get]

theorem Ready.pageMean {l : ∀ i,List (B i)}
    (h : Ready m x (fun i => List.finRange (l i).length)) (f : ∀ i,B i → ℚ)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ t,Fin (l (j t)).length,Ready (m ∘ j) y a →
      Ready (m ∘ j) y (fun i => f (j i) ((l (j i)).get (a i)))) :
    Ready m x (fun i => R67.average (l i) (f i)) := by
  have ht : Ready m x (fun i => (univ:Finset (Fin (l i).length))) :=
    h.toSet.change fun _ => by ext;simp
  exact (ht.setSum _ fun r a ha _ => body r a ha).div
    (h.length.coe.change fun _ => by rw [List.length_finRange])
end Tempo.Joint

namespace R67.Parcel
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P : Finset E} {h : History E} {s : Prices D}
def reply (T : Price.Atlas) (hh : g.Progress P g.cost h) (hs : Pricing.announced g P h s)
    (b : ListOf D) (u : Mask D) :=
  if hb : Law g P h b then
    let M := Pricing.display hh (showList hb) hs
    (M.act T (M.choose T) u).v
  else 0
theorem reply_exact [QCode D] [Fintype E] (T : Price.Atlas) (hh : g.Progress P g.cost h)
    (hs : Pricing.announced g P h s) (d : D) (u : Mask D) :
    across g P h d (fun b => reply T hh hs b u)=(spread hh d).panel.level hh T s u := by
  rw [←agrees hh d,Pricing.Panel.level,dite_eq_left hs]
  unfold averageLevel Pricing.Panel.avg
  apply congrArg
  funext k
  have hl : ∀ x : (spread hh d).Idx, Law g P h (contents hh d x) := by
    rintro ⟨j,t⟩
    exact (actual_list hh j.isLt d ((sheets g P h (Sweep.indexAt j.val)).get_mem t)).1
  dsimp only
  rw [reply,dite_eq_left (hl _)]
  rfl
end
end R67.Parcel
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

namespace Public
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem namesAvailable [∀ i,Nonempty (D i)] (hg : Given m x g) :
    Ready m x (fun i => Parcel.first (D i)) :=
  hg.names.serial.head fun _ => fun he => Finset.univ_nonempty.ne_empty (serial_eq_nil.mp he)


theorem preferred (hh : Public m x g P h) (hu : Ready m x u) :
    Ready m x fun i => Pricing.priority (g i) (P i) (h i) (u i) :=
  ((hh.last hu).ratLt (hh.exposure hu)).bit
theorem interpreted (hh : Public m x g P h) (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (hb : MenuWord m x b) (hl : ∀ i,Law (g i) (P i) (h i) (b i))
    (hs : CanCall m x s) (ha : ∀ i,Pricing.announced (g i) (P i) (h i) (s i)) :
    Priced m x (fun i => Pricing.display (hp i) (showList (hl i)) (ha i)) := by
  refine ⟨hh.labels,hb.openRows,hh.time,hs,?_,?_,?_,?_⟩
  · intro J j y r u hu
    exact (hh.via r).preferred hu
  · intro J j y r u hu
    have ht := hh.via r
    exact (Ready.fixed _ _ (1:ℚ)).ratMin
      ((((Ready.fixed _ _ (2:ℚ)).mul (ht.last hu)).div (ht.exposure hu)).subRat (Ready.fixed _ _ 1))
  · intro J j y r u v hu hv
    exact (hb.packet r u hu).contents.anyOf (fun i d => v i d≠0)
      fun ⦃_ _ _⦄ q _ hd _ => ((hh.graph.names.via (r.comp q)).readTable
        (hv.via q) hd).ne (Ready.fixed _ _ 0)
  intro J j y r u v hu hv
  have hd := (reserve (m ∘ j) y).readTable (hb.packet r u hu) (Ready.fixed _ _ center)
  exact (hu.ne hv).and (((hh.graph.names.via r).readTable hv hd).ne (Ready.fixed _ _ 0))

theorem response (T : Price.Atlas) (hh : Public m x g P h)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (hb : MenuWord m x b) (hl : ∀ i,Law (g i) (P i) (h i) (b i))
    (hs : CanCall m x s) (ha : ∀ i,Pricing.announced (g i) (P i) (h i) (s i)) (hu : Ready m x u) :
    Ready m x (fun i => reply T (hp i) (ha i) (b i) (u i)) := by
  apply ((hh.interpreted hp hb hl hs ha).response T hu).change
  intro i
  rw [reply,dite_eq_left (hl i)]
end Public
end
end Tempo.Joint
