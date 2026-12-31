import RP.SF165.Stop.FastNext

/-! Space for the entire successful list. Each price cap is an
original prize or zero. All counters are nonnegative integers bounded
by the fixed denominator plus the number of loop iterations. -/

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

open Tempo (Small)
variable {n : I → ℕ}

theorem levels : Ready m x (fun i => (s i).levels) :=
  (Ready.fixed _ _ (0:ℚ)).insert (h.all.image _ (fun r _ hv _ =>
    (h.all.via r).readTable (h.prize.via r) hv))

omit [∀ i,DecidableEq (E i)] in
theorem storage (hg : Given m x g) (hn : Meter m x n) :
    Capped m x (fun i (r : Register (V i) (Lot (V i) (E i))) => (s i).sized (n i) r) := by
  have hc := Capped.items h.levels
  have ha := ((Capped.field hg.edges).pair (Capped.field hg.points)).pair (hc.pair hc)
  have hz := Capped.table h.all (Capped.nat ((Small.const _ Units.D).add hn.small))
  exact ((Capped.nat hn.small).pair ((ha.list hn.small).pair hz)).shrink
    (fun _ _ hr => ⟨hr.1,⟨hr.2.1,fun w hw => ⟨⟨trivial,trivial⟩,hr.2.2.1 w hw⟩⟩,hr.2.2.2⟩)

omit [∀ i,DecidableEq (V i)] in
theorem limits : Meter m x (fun i => copies + (s i).keys.card*copies) :=
  (Meter.fixed _ _ copies).add (h.keys.amount.mul (Meter.fixed _ _ copies))

theorem run (hg : Given m x g) (hn : Ready m x N) (k : ℕ) :
    Ready m x (fun i =>
      let A := (s i).auction (g i) (N i) k
      A.run A.limit) := by
  let A := fun i => (s i).auction (g i) (N i) k
  have hl : Meter m x (fun i => (A i).limit) := h.limits
  have hs : Ready m x (fun i => Auction.seed (V i) (Lot (V i) (E i))) :=
    (Ready.fixed _ _ (0:ℕ)).zip ((Ready.nil ..).zip (h.all.constantTable
      (Ready.fixed _ _ Units.D)))
  have ht := h.storage hg hl
  apply (ht.cycle (f:=fun i => (A i).next) hl hs ?_ ?_).change
  · intro i
    exact Shop.iterated ..
  · intro i t he
    rw [Shop.iterated]
    have hu := Shop.sized_run (g i) (N i) k (s i) t
    exact ⟨hu.1.trans he,hu.2.1.trans he,hu.2.2.1,
      fun v => (hu.2.2.2 v).trans (Nat.add_le_add_left he _)⟩
  intro J j y r b hb _
  exact (h.via r).next (hg.via r) (hn.via r) k hb


end Market

end
end R65.Stop.Fast
