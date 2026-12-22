import RP.SF167.TimePerRow
import RP.SF167.Dive
namespace Tempo
open QCode
variable {I : Type} {A B : I → Type} [∀ i,QCode (B i)] {m : Scale} {x : I → Word}
    {l : ∀ i,List (A i)} {o p : ∀ i,Option (B i)}
def firstChoice {A : Type} (u v : Option A) :=
  match u with
  | some e => some e
  | none => v

theorem Ready.firstChoice (ho : Ready m x o) (hp : Ready m x p) :
    Ready m x (fun i => Tempo.firstChoice (o i) (p i)) := by
  apply ho.byOption
  · exact fun r h => (hp.via r).change fun i => by rw [h];rfl
  exact fun _ _ ha h => ha.some.change fun i => by rw [h];rfl

theorem Ready.fixedSearch {α : Type} (l : List α) (f : ∀ i,α → Option (B i))
    (body : ∀ a ∈ l,Ready m x (fun i => f i a)) :
    Ready m x (fun i => l.findSome? (f i)) := by
  induction l with
  | nil => exact Ready.none ..
  | cons a l ih =>
    have ho := body _ List.mem_cons_self
    have hp := ih fun b h => body b (List.mem_cons_of_mem _ h)
    exact (ho.firstChoice hp).change fun _ => by rw [List.findSome?_cons];rfl

theorem Ready.indexSearch (hl : Ready m x (fun i => List.finRange (l i).length))
    (f : ∀ i,A i → Option (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
      ∀ a : ∀ t,Fin (l (j t)).length,Ready m y a →
      Ready m y (fun i => f (j i) ((l (j i)).get (a i)))) :
    Ready m x (fun i => (l i).findSome? (f i)) := by
  have hp := hl.search (fun i => (f i) ∘ (l i).get) (fun r a ha _ => body r a ha)
  exact hp.change fun i => by rw [← List.findSome?_map,List.map_get_finRange]
end Tempo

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

open R67.Parcel R67.Net R67.Parcel.Bucket R67.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}

namespace Public
variable (hh : Public m x g P h)
include hh

omit [(i : I) → DecidableEq (D i)] in
theorem time : CanCall m x (fun i => (g i).publicTime (P i) (h i)) :=
  fun ⦃_ _ _⦄ r _ ha => (hh.via r).exposure ha

theorem once (M : Setup) (hb : MenuWord m x u)
    (hl : ∀ i,Law (g i) (P i) (h i) (u i)) (hu : CanCall m x U)
    {w : ∀ i, Finset (D i) × Finset (Mask (D i))} (hw : Ready m x w) :
    Ready m x (fun i => Parcel.once (g i) (P i) (h i) M (u i) (U i) (w i)) := by
  have hlane : Lane m x (fun i => prepaid (g i) (P i)) (fun i => (u i).packet)
      (fun i => (g i).publicTime (P i) (h i)) U M.C :=
    ⟨hh.graph.prepay hh.prior,hb.packet,hh.time,hu⟩
  have hq : Ready m x (fun i => Parcel.ready (u i) (w i).1 (w i).2) :=
    hw.proj1.newProbe hw.proj2 (hh.graph.names.clear hw.proj1 hb.openRows)
  have ht := hlane.evaluate (M.b*M.cap) (M.b*M.jobs) hq
    (fun i a he => Net.exposure_iff.mpr ((hl i).listed (mem_filter.mp he).1))
  exact ht.mapOpt _ fun r _ hz _ =>
    (hh.graph.via r).column (hh.prior.via r) (hb.packet.via r) (hq.via r) hz

theorem tryList (M : Setup) (hb : MenuWord m x u)
    (hl : ∀ i,Law (g i) (P i) (h i) (u i)) (hu : CanCall m x U) :
    Ready m x (fun i => Parcel.tryList (g i) (P i) (h i) M (u i) (U i)) :=
  (hh.entries M).serial.search _ fun r _ hw _ =>
    (hh.via r).once M (hb.via r) (fun _ => hl _) (hu.via r) hw

theorem options (M : Setup) (hb : MenuWord m x u)
    (hl : ∀ i,Law (g i) (P i) (h i) (u i)) (hu : CanCall m x U)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => (Parcel.options (g i) (P i) (h i) (u i)).findSome?
      fun b => Parcel.tryList (g i) (P i) (h i) M b (U i)) := by
  have ha := hh.tryList M hb hl hu
  have hx := hh.tryList M (hh.primary hb) (fun i => (hl i).primary (hp i)) hu
  exact (ha.firstChoice (hx.firstChoice (Ready.none ..))).change fun _ => rfl

theorem search (M : Setup) (hd : Ready m x d) (hu : CanCall m x U)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => Parcel.search (g i) (P i) (h i) M (d i) (U i)) := by
  apply Ready.fixedSearch
  intro a ha
  have hv := hh.menus (Sweep.indexAt a)
  apply hv.enum.indexSearch
  intro J j y r z hz
  exact (hh.via r).options M ((hh.via r).actual (hv.point r z hz) (hd.via r) a)
    (fun i => (actual_list (hp _) (List.mem_range.mp ha) _ (List.get_mem _ (z i))).1)
    (hu.via r) (fun _ => hp _)
end Public
end Tempo
