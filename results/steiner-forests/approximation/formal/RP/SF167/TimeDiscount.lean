import RP.SF167.TimeSplitRead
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

open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

open Rebate
variable {key : ∀ i,E i → Finset (V i)} {n : I → ℕ}
    {z : ∀ i,ListState (V i) (E i)} {r₀ : ∀ i, PaidState (V i)}
    {l : ∀ i,List (ListState (V i) (E i))}


namespace Given
variable (hg : Given m x g) (hk : CanCall m x key)
include hg hk

omit [(i : I) → DecidableEq (D i)] in
theorem descents (ha : Ready m x a) (hz : Ready m x z) (hn : Meter m x n) :
    Ready m x (fun i => trail (Rebate.slide (key i) (a i)) (n i) (z i)) := by
  obtain ⟨u,hu,hp⟩ := hz.proj2.proj1.rates
  obtain ⟨v,hv,hw⟩ := hz.proj2.proj2.rates
  let d := fun i => (u i).combine (v i)
  let c := fun i => (d i).grow (n i)
  have he (i) : controlled (d i) m (z i) :=
    ⟨⟨trivial,trivial⟩,fun a => (hp i a).lift1 _,fun e => (hw i e).lift2 _⟩
  have hh : Small (fun i => m.size (x i)) (fun i => (c i).bits) :=
    (hu.add hv).add ((Small.const _ 2).mul hn.small)
  have ht : Capped m x (fun i => controlled (c i) m) :=
    ((Capped.field hg.edges).pair (Capped.field hg.points)).pair
      ((Capped.table hg.points (Capped.chart hh)).pair (Capped.table hg.edges (Capped.chart hh)))
  exact ht.stages hn hz (fun i r h => slides (he i) (key i) (a i) h)
    (fun r _ hs _ => (hg.via r).slide (hk.via r) (ha.via r) hs)

omit [(i : I) → DecidableEq (D i)] in
theorem ascents (ha : Ready m x a) (hl : Ready m x l) :
    Ready m x (fun i => (l i).foldr (reverseOne (key i) (a i)) (Rebate.clear (V i))) := by
  have ht := hl.map (fun i => chargeAt (key i) (a i)) fun r _ hz _ =>
    (hg.via r).feeOf (hk.via r) (ha.via r) hz
  obtain ⟨d,hd,he⟩ := ht.numbers
  have hc := Capped.covers (x:=x) (m:=m) hd hl.lengthBound
  have hw := ((Capped.field hg.points).pair (Capped.table hg.points hc)).tame
    (l:=l) (v:=fun i => Rebate.clear (V i)) (f:=fun i => reverseOne (key i) (a i))
    (fun i t e => ⟨trivial,fun v => (award_size (d:=d i) (m:=m) (key i) (a i)
      (fun _ hz => he i _ (List.mem_map_of_mem (e.subset hz))) v).more e.length_le⟩)
  exact hl.induct hg.noPrice hw (fun r _ _ hz hu _ =>
    (hg.via r).upstairs (hk.via r) (ha.via r) hz hu)

omit [(i : I) → DecidableEq (D i)] in
theorem discounts (ha : Ready m x a) (hp : Ready m x p) (hw : Ready m x w)
    (hf : Ready m x F) (hs : Ready m x S) :
    Ready m x (fun i => Calc.discounts (key i) (a i) (F i) (S i) (p i) (w i)) := by
  have hz := (hf.zip hs).zip (hp.zip hw)
  have hd := hg.descents hk ha hz (hs.amount.add hf.amount)
  exact (hg.ascents hk ha hd).proj2.change fun i => by rw [fold_eq];rfl

omit hk in
omit [(i : I) → DecidableEq (D i)] in
theorem localPrice (hf : Ready m x F) (hp : Ready m x p) (hu : Ready m x H) :
    Ready m x (fun i => Track.localPrice (g i) (F i) (p i) (H i)) := by
  have ht := hp.function hg.points
  have he := (hg.partEdges hf hf hu).live hg.cost
  have hl := hu.live ht
  apply hu.serial.headOpt.byOption
  · exact fun r h => (hg.noPrice.proj2.via r).change fun i => by
      rw [Track.localPrice,h];rfl
  intro J j y r a ha h
  have h₁ := hg.via r
  have hx := (hu.serial.via r).cheapest (f:=fun i a => -(p (j i) a))
    (fun ⦃_ _ _⦄ t _ hb => (ht (r.comp t) _ hb).negate) ha
  exact (h₁.discounts (h₁.face (hf.via r) hx) hx (hp.via r) h₁.weights (he.via r) (hl.via r)).change
    fun i => by rw [Track.localPrice,h]

omit hk in
omit [(i : I) → DecidableEq (D i)] in
theorem salesPrice (hf : Ready m x F) (hp : Ready m x p) :
    Ready m x (fun i => Track.price (g i) (F i) (p i)) := by
  apply hg.points.table
  intro J j y r a ha
  let z := hg.via r
  exact z.points.readTable (z.localPrice (hf.via r) (hp.via r) (z.block (hf.via r) ha)) ha
end Given
end Tempo
