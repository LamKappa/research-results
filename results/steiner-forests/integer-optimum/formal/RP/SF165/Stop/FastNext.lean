import RP.SF165.Stop.FastShop
import RP.SF165.Stop.Range

/-! Updating integral debt counters on every branch of the fixed loop. -/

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

variable {d : ∀ i,V i → ℕ} {r : ∀ i, Register (V i) (Lot (V i) (E i))}

theorem quotes (hd : Ready m x d) : Ready m x (fun i => Units.quote (s i).prize (d i)) := by
  apply h.all.table
  intro J j y z v hv
  have hh := h.via z
  have hp := hh.all.readTable hh.prize hv
  have hq := hh.all.readTable (hd.via z) hv
  exact hp.subRat (((Ready.fixed _ _ Cfg.h).mul hq.coe).mul hp)

theorem earned (hd : Ready m x d) : Ready m x (fun i => earn (d i)) := by
  apply h.all.table
  intro J j y z v hv
  exact ((h.all.via z).readTable (hd.via z) hv).subNat (Ready.fixed _ _ 1)

theorem spent (hd : Ready m x d) (hs : Ready m x S) :
    Ready m x (fun i => spend (d i) (S i)) := by
  apply h.all.table
  intro J j y z v hv
  exact ((h.all.via z).readTable (hd.via z) hv).addNat
    ((hv.setMem (hs.via z)).ite (Ready.fixed _ _ 1) (Ready.fixed _ _ 0))

theorem next (hg : Given m x g) (hn : Ready m x N) (k : ℕ) (hr : Ready m x r) :
    Ready m x (fun i => ((s i).auction (g i) (N i) k).next (r i)) := by
  let f := fun i => (s i).select (g i) (N i) k (Units.quote (s i).prize (r i).2.2)
  have hs : Ready m x f := h.select hg hn (h.quotes hr.proj2.proj2) k
  have hc : Judge m x (fun i => (r i).1 < copies) :=
    ((Ready.fixed _ _ copies).natLe hr.proj1).neg.iff fun _ => not_le
  apply hc.cases
  · let P := fun i => (r i).1 < copies
    have he : Refines m x (fun i : Subtype P => x i.val) Subtype.val :=
      Tempo.Joint.Fast.self ..
    apply (hs.via he).byOption
    · intro J j y z hh
      have hw := hr.via (he.comp z)
      exact ((hw.proj1.addNat (Ready.fixed _ _ 1)).zip (hw.proj2.proj1.zip
        ((h.via (he.comp z)).earned hw.proj2.proj2))).change fun i => by
          rw [Auction.next,ite_eq_left (j i).property]
          dsimp only [Shop.auction]
          rw [show (s (j i)).select _ _ k _ = none from hh i]
    intro J j y z w hw hh
    have ht := hr.via (he.comp z)
    exact (ht.proj1.zip ((hw.cons ht.proj2.proj1).zip
      ((h.via (he.comp z)).spent ht.proj2.proj2 hw.proj1.proj2))).change fun i => by
        rw [Auction.next,ite_eq_left (j i).property]
        dsimp only [Shop.auction]
        rw [show (s (j i)).select _ _ k _ = some (w i) from hh i]
  exact (hr.pull _).change fun i => by rw [Auction.next,ite_eq_right i.property]


end Market

end
end R65.Stop.Fast
