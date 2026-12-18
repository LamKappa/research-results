import RP.Tempo.Price
import RP.Tempo.Filter
import RP.SF85.Quoted

namespace Tempo
open Finset QCode Rates

variable {I J : Type} {A : I → Type} [∀ i,QCode (A i)] [∀ i,DecidableEq (A i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {b : ∀ i,Pool (A i)} {a : ∀ i,A i} {S : ∀ i,Finset (A i)}

structure Priced (m : Scale) (x : I → Word) (b : ∀ i,Pool (A i)) : Prop where
  keys : Ready m x (fun i => (b i).keys)
  eligible : Ready m x (fun i => (b i).eligible)
  linked : ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄, Refines m x y j →
    ∀ u v : ∀ t,A (j t), Ready m y u → Ready m y v →
      Judge m y (fun t => (b (j t)).links (u t) (v t)=true)
  rate : CanCall m x (fun i => (b i).s)
  exposure : CanCall m x (fun i => (b i).y)
  ratio : CanCall m x (fun i => (b i).x)

namespace Priced
omit [(i : I) → DecidableEq (A i)] in
theorem via (h : Priced m x b) (r : Refines m x y j) : Priced m y (fun i => b (j i)) :=
  ⟨h.keys.via r,h.eligible.via r,fun ⦃_ _ _⦄ u => h.linked (r.comp u),
     h.rate.via r,h.exposure.via r,h.ratio.via r⟩

theorem touched (h : Priced m x b) (ha : Ready m x a) :
    Ready m x (fun i => (b i).touched (a i)) :=
  h.keys.keep _ fun r v hv _ => (hv.ne (ha.via r)).and
    (h.linked r _ v (ha.via r) hv)

theorem cost (h : Priced m x b) (hs : Ready m x S) (ha : Ready m x a) :
    Ready m x (fun i => (b i).load (S i) (a i)) := by
  have hu := (h.touched ha).setSum
    (fun i e => (b i).outside (S i) e * (b i).y e) (by
      intro J j y r e he _
      exact ((he.setMem (hs.via r)).ite (Ready.fixed _ _ 0)
        (h.rate r e he).offer).mul (h.exposure r e he))
  exact hu.div (h.exposure.atValue ha)

omit [(i : I) → DecidableEq (A i)] in
theorem quota (h : Priced m x b) (ha : Ready m x a) :
    Ready m x (fun i => (b i).budget (a i)) :=
  let hd := h.rate.atValue ha
  hd.subRat hd.discount

theorem step (h : Priced m x b) (hs : Ready m x S) :
    Ready m x (fun i => (b i).step (S i)) :=
  hs.keep _ fun r _ ha _ =>
    ((h.via r).cost (hs.via r) ha).ratLe ((h.via r).quota ha)

theorem closed (h : Priced m x b) :
    Ready m x (fun i => (b i).active) := by
  have hc := h.eligible.space.mul
    ((Small.const _ 4).add ((Small.const _ 2).mul h.eligible.space))
  have eq (i : I) (k : ℕ) :
      (b i).step^[k] (b i).eligible=(b i).loop (b i).eligible k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Pool.loop,ih]
  refine (h.eligible.serial.repeat (w:=fun i => (b i).step) h.eligible hc ?_
    (fun r _ hs _ => (h.via r).step hs)).change ?_
  · intro i k _
    rw [eq]
    exact smaller_set m ((b i).loop_sub ..)
  intro i
  rw [eq,length_serial];rfl

theorem amount (h : Priced m x b) (ha : Ready m x a) :
    Ready m x (fun i => (b i).chargeRate (a i)) :=
  (ha.setMem h.closed).ite (h.cost h.closed ha)
    ((ha.setMem h.eligible).ite (h.quota ha) (Ready.fixed _ _ 0))

theorem answer (h : Priced m x b) (ha : Ready m x a) :
    Ready m x (fun i => ((b i).answer (a i)).v) := by
  have hr (z : State) := (h.rate.atValue ha).reply
    (h.ratio.atValue ha) (h.amount ha) z
  refine ((ha.setMem h.closed).ite (hr .openQ)
    ((ha.setMem h.eligible).ite (hr .closed) (hr .absent))).change ?_
  intro i
  rw [Pool.answer,Pool.state]
  split
  · rfl
  split <;> rfl
end Priced
end Tempo
