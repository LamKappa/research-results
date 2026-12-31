import RP.SF165.Stop.FastSlots
import RP.SF165.Stop.FastBake
import RP.SF165.Stop.Batch
import RP.SF167.SyncBits

/-! Uniform activation batches. The physical program reads a single cell
by its fixed label. It never needs a sample of the analytic distribution. -/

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

variable {z : I → Cell} {r : ∀ i,Row (Lot (V i) (E i))}

theorem layout (hg : Given m x g) (hn : Ready m x N) (k : ℕ) :
    Ready m x (fun i => ((s i).auction (g i) (N i) k).layout) := by
  have hm := (h.bake hg hn k).concatMap (fun _ w => List.replicate width w)
    (fun _ _ hw _ => (Meter.fixed _ _ width).replicate hw)
  exact assignment (V:=V) (W:=fun i => Lot (V i) (E i)) (area:=fun _ w => w.1.2) (fun ⦃_ _ _⦄ _ _ hw => hw.proj1.proj2)
    (h.prize.function h.all) hm

omit h
omit [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] in
theorem extra_set (hr : Ready m x r) (hv : Ready m x v) :
    Ready m x (fun i => extra (fun w => w.1.2) (r i) (v i)) := by
  have hu := cells m x
  have ht : Ready m x (fun i => occupied (fun w => w.1.2) (r i) (v i)) := by
    apply hu.keep
    intro J j y u a ha _
    have hw := (hu.via u).readTable (hr.via u) ha
    exact (hv.via u).setMem (cover (V:=fun i => V (j i)) (W:=fun i => Lot (V (j i)) (E (j i)))
      (area:=fun _ w => w.1.2)
      (fun ⦃_ _ _⦄ _ _ h' => h'.proj1.proj2) hw)
  exact ((hu.diff ht).serial.take ((Ready.fixed _ _ visits).subNat ht.card)).toSet

include h

omit [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] in
theorem fill (hr : Ready m x r) (hz : Ready m x z) :
    Ready m x (fun i => supplement (s i).keys (fun w => w.1.2) (r i) (z i)) :=
  h.keys.keep _ fun u _ hv _ => (hz.via u).setMem (extra_set (hr.via u) hv)

omit [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] in
theorem singles (hs : Ready m x S) :
    Ready m x (fun i => (S i).serial.map ((s i).single (E:=E i))) :=
  hs.serial.map _ fun u _ hv _ => (h.via u).single hv

theorem batch (hg : Given m x g) (hn : Ready m x N) (k : ℕ)
    {j₀ : I → Draw} (hj : Ready m x j₀) :
    Ready m x (fun i => ((s i).auction (g i) (N i) k).batch (j₀ i)) := by
  apply hj.byOption
  · intro J j y u hh
    exact ((h.via u).singles (E:=fun i => E (j i)) (h.keys.via u)).change
      fun i => by rw [hh];rfl
  intro J j y u a ha hh
  have hl := (h.layout hg hn k).via u
  have hf := (h.via u).fill hl ha
  exact (((cells _ _).readTable hl ha).append ((h.via u).singles hf)).change
    fun i => by rw [hh];rfl


end Market

end
end R65.Stop.Fast
