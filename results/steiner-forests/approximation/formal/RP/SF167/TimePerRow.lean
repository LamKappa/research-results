import RP.SF167.TimeDeals
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R67.Parcel R67.Net R67.Parcel.Bucket R67.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}

namespace Lane
variable (e : Lane m x g f Y U C)
include e

theorem taskFor (n : ℕ) (hq : Ready m x q₀) (hb : Ready m x B) :
    Ready m x (fun i => Parcel.taskFor (g i) (f i) (Y i) (U i) C n (q₀ i) (B i)) := by
  have hp := hq.probeFields
  have hh := hp.proj2.proj2.diff hb
  have hu := (hp.proj2.proj1.setSum _ fun r a ha _ => e.prizes r a ha).add
    (hb.setSum _ fun r a ha _ => e.prizes r a ha)
  exact e.graph.outcome (hp.proj1.union (hb.collected e.pouch)) n
    (e.graph.amount e.pouch e.rates e.prizes C hh) hu

theorem commissioned (n : ℕ) (hq : Ready m x q₀) (hb : Ready m x B)
    (hy : ∀ i,∀ a ∈ (q₀ i).pool,0 < Y i a)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C ((q₀ i).pool \ B i)) :
    Ready m x (fun i => (Parcel.taskFor (g i) (f i) (Y i) (U i) C n (q₀ i) (B i)).map
      fun W => loaded (B i) (Dispatch.loads (g i) (f i) (Y i) (U i) C ((q₀ i).pool \ B i) W)) := by
  have hh := hq.probeFields.proj2.proj2.diff hb
  apply (e.taskFor n hq hb).mapOpt
  intro J j y r w hw ht
  have hz := (e.via r).delivery (hh.via r)
    (fun i a ha => hy _ a (mem_sdiff.mp ha).1) (fun _ => hc _) hw
    (fun i => (Parcel.realizes (ht i)).2.1)
  exact hz.proj1.newStock ((hb.via r).union hz.proj2) (Ready.fixed ..)

theorem perRow (n : ℕ) (hq : Ready m x q₀) (hb : Ready m x B)
    (hy : ∀ i,∀ a ∈ (q₀ i).pool,0 < Y i a) :
    Ready m x (fun i => Parcel.perRow (g i) (f i) (Y i) (U i) C n (q₀ i) (B i)) := by
  have hm := hq.probeFields.proj2.proj2.diff hb
  apply (e.alertId hm).byOption
  · intro J j y r ht
    have hh := (e.via r).commissioned n (hq.via r) (hb.via r) (fun _ => hy _)
      (fun i => unflagged.mp (ht i))
    exact hh.change fun i => by dsimp only [Parcel.perRow];rw [ht]
  intro J j y r k hk he
  have h₁ := (e.via r).first (hm.via r) hk (fun i a ha => hy _ a (mem_sdiff.mp ha).1)
  have h₂ := h₁.mapOpt
    (fun i a => (⟨a.1,a.2,false⟩:Stock (E (j i)) (D (j i))))
    (fun _ _ h _ => h.proj1.newStock h.proj2 (Ready.fixed ..))
  exact h₂.change fun i => by dsimp only [Parcel.perRow]; rw [he,Option.map_map];rfl

theorem evaluate (k n : ℕ) (hq : Ready m x q₀)
    (hy : ∀ i,∀ a ∈ (q₀ i).pool,0 < Y i a) :
    Ready m x (fun i => evaluateAll (g i) (f i) (Y i) C k n (U i) (q₀ i)) :=
  (hq.probeFields.proj2.proj2.bounded k).serial.search _ fun r _ hb _ =>
    (e.via r).perRow n (hq.via r) hb fun _ => hy _

end Lane
end Tempo
