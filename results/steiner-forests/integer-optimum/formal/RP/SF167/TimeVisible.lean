import RP.SF167.TimeDictionary
import RP.SF167.Packets
namespace Tempo
open Finset R67

theorem maxFirst (S : Finset ℚ) :
    (firstMin (fun x => 0-x) S.serial).getD 0 =
    if h : S.Nonempty then S.max' h else 0 := by
  rcases firstMin_spec (fun x => 0-x) S.serial with h|⟨x,h,hx,ht⟩
  · have hs := serial_eq_nil.mp h.2
    rw [h.1,hs]
    simp
  have hu := mem_serial.mp hx
  have hs : S.Nonempty := ⟨x,hu⟩
  rw [h,dite_eq_left hs]
  apply le_antisymm (le_max' S x hu)
  apply max'_le
  intro y hy
  have he := ht y (mem_serial.mpr hy)
  exact (sub_le_sub_iff_left _).mp he

variable {I : Type} {m : Scale} {x : I → Word}

theorem Ready.peak {S : I → Finset ℚ} (h : Ready m x S) :
    Ready m x (fun i => if ht : (S i).Nonempty then (S i).max' ht else 0) :=
  ((h.serial.least (f:=fun _ v => 0-v)
    (fun ⦃_ _ _⦄ _ _ ha => (Ready.fixed _ _ 0).subRat ha)).fromOption
      (Ready.fixed _ _ 0)).change fun _ => maxFirst _

theorem Ready.ratLt {a b : I → ℚ} (h : Ready m x a) (g : Ready m x b) :
    Judge m x (fun i => a i<b i) := (g.ratLe h).neg.iff fun _ => not_le

theorem Ready.ratMin {a b : I → ℚ} (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => min (a i) (b i)) :=
  ((h.ratLe g).ite h g).change fun _ => (min_def ..).symm

theorem Judge.imp {p q : I → Prop} (h : Judge m x p) (g : Judge m x q) :
    Judge m x (fun i => p i → q i) := (h.neg.or g).iff fun _ => by tauto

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


namespace Public
open R67.Net
variable {u v : ∀ i,Mask (D i)}

omit [(i : I) → DecidableEq (D i)] in
theorem death (hh : Public m x g P h) (hd : Ready m x d) :
    Ready m x (fun i => (g i).death (P i) (h i) (d i)) :=
  let hv := hh.graph.ask.atValue hd
  hh.waited hv.proj1 hv.proj2

omit [(i : I) → DecidableEq (V i)] in
theorem words (hh : Public m x g P h) (hu : Ready m x u) :
    Ready m x (fun i => activeD (u i)) :=
  hh.graph.names.keep (fun i d => u i d ≠ 0) fun r _ hd _ =>
    ((hh.graph.names.via r).readTable (hu.via r) hd).ne (Ready.fixed _ _ 0)

theorem last (hh : Public m x g P h) (hu : Ready m x u) :
    Ready m x (fun i => (g i).lastVisit (P i) (h i) (u i)) :=
  ((hh.words hu).image (fun i => (g i).death (P i) (h i))
    fun r _ hd _ => (hh.via r).death hd).peak

theorem fraction (hh : Public m x g P h) (hu : Ready m x u) :
    Ready m x (fun i => (g i).x (P i) (h i) (u i)) :=
  (hh.exposure hu).div (hh.last hu)

theorem shown (hh : Public m x g P h) (n : ℕ) :
    Ready m x (fun i => Badge.displayed (g i) (P i) (h i) n) :=
  hh.labels.keep (fun i v => Tickets.frac n ≤ (g i).x (P i) (h i) v)
    fun r _ hv _ => (Ready.fixed _ _ _).ratLe ((hh.via r).fraction hv)

omit [(i : I) → DecidableEq (V i)] in
theorem part (hh : Public m x g P h) (hu : Ready m x u) (hv : Ready m x v) :
    Judge m x (fun i => Badge.part (u i) (v i)) := by
  have ht := hh.graph.names.forAll (fun i d => u i d ≠ 0 → v i d ≠ 0) (by
    intro J j y r d hd _
    have hz := hh.graph.names.via r
    exact ((hz.readTable (hu.via r) hd).ne (Ready.fixed _ _ 0)).imp
      ((hz.readTable (hv.via r) hd).ne (Ready.fixed _ _ 0)))
  exact ht.iff fun _ => by simp [Badge.part]

theorem lower (hh : Public m x g P h) (n : ℕ) (hu : Ready m x u) :
    Ready m x (fun i => Badge.lower (g i) (P i) (h i) n (u i)) :=
  (hh.shown n).keep _ fun r _ hv _ => (hh.via r).part hv (hu.via r)

theorem rights (hh : Public m x g P h) (n : ℕ) (hu : Ready m x u) :
    Ready m x (fun i => Badge.wanted (g i) (P i) (h i) n (u i)) :=
  let hl := hh.lower n hu
  (((hh.fraction hu).ratLe (Ready.fixed _ _ 1)).and
    (hl.card.natLe (Ready.fixed _ _ (Badge.cap n)))).ite (hu.insert hl) hu.singleton

theorem copies (hh : Public m x g P h) (d n : ℕ) :
    Ready m x (fun i => Tickets.replicas (Badge.displayed (g i) (P i) (h i) n)
      (Badge.wanted (g i) (P i) (h i) d)) :=
  (hh.shown n).biUnion _ fun r _ hu _ =>
    ((hh.via r).rights d hu).image _ (fun t _ hv _ => (hu.via t).zip hv)
end Public
end Tempo
