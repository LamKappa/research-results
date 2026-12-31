import RP.SF167.TimeRouteCells
import RP.SF167.TimePackets
namespace Tempo
open QCode Finset
variable {I α : Type} {m : Scale} {x : I → Word}

theorem Judge.allFixed [Fintype α] (p : I → α → Prop)
    (h : ∀ a,Judge m x (fun i => p i a)) : Judge m x (fun i => ∀ a,p i a) := by
  classical
  have hh (S : Finset α) : Judge m x (fun i => ∀ a ∈ S,p i a) := by
    induction S using Finset.induction_on with
    | empty => exact (Judge.fixed _ _ True).iff fun i => by simp
    | insert a S _ ih =>
      exact ((h a).and ih).iff fun _ => by simp
  exact (hh univ).iff fun _ => by simp

theorem Ready.fixedMap {B : I → Type} [∀ i,QCode (B i)] (l : List α) (f : ∀ i,α → B i)
    (h : ∀ a,Ready m x (fun i => f i a)) :
    Ready m x (fun i => l.map (f i)) := by
  induction l with
  | nil => exact Ready.nil ..
  | cons a l ih => exact (h a).cons ih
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

open R67.Parcel R67.Net

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.endsAt {A : I → Type} [∀ i,QCode (A i)] (hg : Given m x g)
    {f : ∀ i,A i → Pouch (D i)} (hf : CanCall m x f)
    {a : ∀ i,A i} (ha : Ready m x a) {b : I → Arm} (hb : Ready m x b) :
    Ready m x (fun i => (g i).endsAt (f i) (a i,b i)) := by
  have hv := (reserve m x).readTable (hf.atValue ha) hb.proj1
  have hw := hg.ask.atValue hv
  exact hb.proj2.flag.ite hw.proj2 hw.proj1

omit [(i : I) → DecidableEq (D i)] in
theorem Given.near (hg : Given m x g) {t : I → ℚ} (ha : Ready m x a)
    (hb : Ready m x b) (ht : Ready m x t) :
    Judge m x (fun i => closeBy (g i) (a i) (b i) (t i)) :=
  (hg.can hg.edges ha hb).and
    ((hg.direct ha hb).ratLe ((Ready.fixed _ _ R67.p).mul ht))

namespace Public
variable {b : ∀ i,ListOf (D i)} {u : ∀ i,Mask (D i)}
    {z : ∀ i,Tickets.Page (Mask (D i)) (D i)}

omit [(i : I) → DecidableEq (D i)] in
theorem close (hh : Public m x g P h) (hb : MenuWord m x b)
    (hu : Ready m x u) {r : I → ℚ} (hr : Ready m x r) :
    Judge m x (fun i => Parcel.close (prepaid (g i) (P i)) (b i).packet (u i) (r i)) := by
  have hv (a : Arm) := hh.graph.endsAt hb.packet hu (Ready.fixed m x a)
  exact Judge.allFixed _ fun x => Judge.allFixed _ fun y =>
    (hh.graph.prepay hh.prior).near (hv x) (hv y) hr

theorem actual (hh : Public m x g P h) (hz : Offers m x z) (hd : Ready m x d) (j : ℕ) :
    MenuWord m x (fun i => realList (g i) (P i) (h i) j (d i) (z i)) := by
  have hk := hh.display (R67.Sweep.indexAt j) hz hd
  refine ⟨?_,hk.packet⟩
  exact hk.openRows.keep _ (fun r _ hu _ =>
    (hh.via r).close (hk.via r) hu
      ((Ready.fixed _ _ (R67.Sweep.limitAt (R67.Sweep.indexAt j):ℚ)).mul
        ((hh.via r).exposure hu)))
end Public
end Tempo
