import RP.SF165.Supply.TimeFleet

/-! Every locked set is a bounded set of original IDs and available
modes. Repeated modes disappear before the current row is queried. -/
namespace R65.Supply.Cost
noncomputable section
open Tempo (Scale Word)
open Tempo.Joint
open QCode Finset
open R67 hiding Net Menu Width Pouch center packSize prec Setup
open R65.Supply.Sale
open scoped Classical

variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i,V i} {e : ∀ i,E i} {d : ∀ i,D i}
    {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Menu (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}

open Sale.Bucket Sale.Dispatch
variable {H : ∀ i,Finset (D i)} {W : ∀ i,Finset (T i × Option (D i))}
    {z : ∀ i,T i → Option (D i)} {C : Dial}

omit [∀ i,Fintype (D i)] in
theorem possibilities (hf : CanCall m x f) (hm : Ready m x M) (k : ℕ) :
    Ready m x (fun i => Sale.range (f i) (M i) k) := by
  apply Ready.picks
  apply hm.biUnion
  intro J j y r i hi _
  exact (menu_choices (hf r i hi)).toSet.image _ fun q _ hv _ => (hi.via q).zip hv

omit [∀ i,DecidableEq (T i)] [∀ i,Fintype (D i)] in
theorem principal (hf : CanCall m x f) (hH : Ready m x H) (hb : Ready m x B)
    (hz : CanCall m x z) :
    Ready m x (fun i => Sale.principal (H i) (f i) (B i) (z i)) := by
  apply hH.union
  apply hb.biUnion
  intro J j y r i hi _
  exact contents (packet (hf r i hi) (hz r i hi))

namespace Controller
variable (h : Controller m x g f Y U C)
include h

theorem ask (n : ℕ) (hm : Ready m x M) (hh : Ready m x H) (hc : Ready m x c)
    (hb : Ready m x B) (hz : CanCall m x z) :
    Ready m x (fun i => Sale.ask (g i) (f i) (Y i) (U i) C n (M i) (H i) (c i) (B i) (z i)) := by
  have hp := principal h.pouch hh hb hz
  have hv := hc.add (hb.setSum (fun i => Sale.actual (f i) (U i) (z i))
    (fun r _ hi _ => actualPrize (h.pouch.via r) (h.prizes.via r) (hz.via r) hi))
  exact h.graph.outcome hp n (amount h.graph h.pouch h.rates h.prizes C (hm.diff hb)) hv

theorem commissioned (n : ℕ) (hm : Ready m x M) (hh : Ready m x H) (hc : Ready m x c)
    (hb : Ready m x B) (hz : CanCall m x z)
    (hy : ∀ i,∀ a ∈ M i,0 < Y i a)
    (ht : ∀ i,Clean (g i) (f i) (Y i) (U i) C (M i \ B i)) :
    Ready m x (fun i => (Sale.ask (g i) (f i) (Y i) (U i) C n (M i) (H i) (c i) (B i) (z i)).map
      fun W => let q := Dispatch.loads (g i) (f i) (Y i) (U i) C (M i \ B i) W
               (q.items,B i ∪ q.names,true)) := by
  have hu := hm.diff hb
  apply (h.ask n hm hh hc hb hz).mapOpt
  intro J j y r w hw he
  have hd := (h.via r).delivery (hu.via r)
    (fun _ a ha => hy _ a (mem_sdiff.mp ha).1) (fun _ => ht _) hw
    (fun i => (Parcel.realizes (he i)).2.1)
  exact hd.proj1.zip (((hb.via r).union hd.proj2).zip (Ready.fixed ..))

theorem perRow (n : ℕ) (hm : Ready m x M) (hh : Ready m x H) (hc : Ready m x c)
    (hb : Ready m x B) (hz : CanCall m x z)
    (hy : ∀ i,∀ a ∈ M i,0 < Y i a) :
    Ready m x (fun i => Sale.perRow (g i) (f i) (Y i) (U i) C n
      (M i) (H i) (c i) (B i) (z i)) := by
  have hu := hm.diff hb
  apply (h.alertId hu).byOption
  · intro J j y r ht
    have hd := (h.via r).commissioned n (hm.via r) (hh.via r) (hc.via r)
      (hb.via r) (hz.via r) (fun _ => hy _) (fun i => unflagged.mp (ht i))
    exact hd.change fun i => by dsimp only [Sale.perRow];rw [ht]
  intro J j y r k hk he
  have h₁ := (h.via r).first (hu.via r) hk (fun _ a ha => hy _ a (mem_sdiff.mp ha).1)
  have h₂ := h₁.mapOpt
    (fun _ a => (a.1,a.2,false))
    (fun _ _ h _ => h.proj1.zip (h.proj2.zip (Ready.fixed ..)))
  exact h₂.change fun i => by dsimp only [Sale.perRow];rw [he,Option.map_map];rfl

theorem run (k n : ℕ) (hm : Ready m x M) (hh : Ready m x H) (hc : Ready m x c)
    (hy : ∀ i,∀ a ∈ M i,0 < Y i a) :
    Ready m x (fun i => Sale.run (g i) (f i) (Y i) (U i) C k n (M i) (H i) (c i)) := by
  apply (possibilities h.pouch hm k).serial.search
  intro J j y r a ha _
  exact (h.via r).perRow n (hm.via r) (hh.via r) (hc.via r)
    (ha.image _ (fun _ _ hw _ => hw.proj1))
    (fun ⦃_ _ _⦄ t _ hi => selectedBy (ha.via t) hi) (fun _ => hy _)

end Controller
end
end R65.Supply.Cost
