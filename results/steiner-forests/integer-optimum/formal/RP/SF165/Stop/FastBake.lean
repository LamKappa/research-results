import RP.SF165.Stop.FastRange
import RP.SF165.Stop.BakeEq
import RP.SF167.SyncCoins

/-! The number of repeated units per list entry is a fixed integer.
Completing the outstanding units does not loop on the prize denominator. -/

namespace R65.Stop.Fast
noncomputable section
open QCode Finset R67 R67.Net Tempo.Joint
open scoped Classical
variable {I J : Type} {m : I → Tempo.Scale} {x : I → Tempo.Word} {y : J → Tempo.Word} {j : J → I}
  {V E D : I → Type}
  [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
  [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
  [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)]
  {g : ∀ i,Net (V i) (E i) (D i)} {P N F : ∀ i,Finset (E i)}
  {S U L : ∀ i,Finset (V i)} {p q : ∀ i,V i → ℚ}
  {a b c : I → ℚ} {u v : ∀ i,V i}

open R65.Stop.Units
namespace Market
variable {s : ∀ i,Shop (V i)} (h : Market m x s)
include h

omit [∀ i,DecidableEq (E i)] [∀ i,Fintype (E i)] in
theorem single (hu : Ready m x u) :
    Ready m x (fun i => ((s i).single (u i) : Lot (V i) (E i))) := by
  have hp := h.all.readTable h.prize hu
  exact ((Ready.vac m x E).zip hu.singleton).zip (hp.zip hp)

omit [∀ i,DecidableEq (E i)] [∀ i,Fintype (E i)] in
theorem spare {l : ∀ i,List (Lot (V i) (E i))} (hl : Ready m x l) (n : ℕ) :
    Ready m x (fun i => (s i).keys.serial.flatMap fun v =>
      List.replicate (n - count (fun w => w.1.2) (l i) v) ((s i).single (E:=E i) v)) := by
  apply h.keys.serial.concatMap
  intro J j y r v hv _
  have ht := (hl.via r).filter (fun i w => v i ∈ w.1.2)
    fun b _ hw _ => (hv.via b).setMem hw.proj1.proj2
  have hc := (Ready.fixed _ _ n).subNat ht.length
  have hm := (Meter.fixed _ _ n).smaller hc (fun _ => Nat.sub_le _ _)
  exact hm.replicate ((h.via r).single hv)

omit h in
theorem assemble {W : I → Type} [∀ i,QCode (W i)]
    {A : ∀ i, Auction (V i) (W i)} {r : ∀ i, Register (V i) (W i)}
    (hr : Ready m x r)
    (he : ∀ l : ∀ i,List (W i), Ready m x l → Ready m x (fun i => (A i).spare (l i))) :
    Ready m x (fun i => Units.fill (A i) (r i)) := by
  have hl := hr.proj2.proj1
  exact hl.append (he _ hl)

theorem bake (hg : Given m x g) (hn : Ready m x N) (k : ℕ) :
    Ready m x (fun i => ((s i).auction (g i) (N i) k).bake) := by
  have hs := assemble (A:=fun i => (s i).auction (g i) (N i) k) (h.run hg hn k)
    (fun _ hl => h.spare hl copies)
  exact hs.change fun _ => from_register _

end Market

end
end R65.Stop.Fast
