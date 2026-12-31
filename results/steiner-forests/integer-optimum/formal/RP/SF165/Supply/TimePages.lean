import RP.SF165.Supply.TimeQuotes

/-! Timed public choice of the first negative action or the cheapest
visible row table, evaluated on exactly the same price chart. -/
namespace R65.Supply.Cost
noncomputable section
open Tempo (Scale Word)
open Tempo.Joint
open QCode Finset
open R67 hiding Net Menu Width Pouch center packSize prec Setup Stamp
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

open R65.Supply.Road
open Tempo (Chart Small tick_count trail trail_length minimum_set)
open R67.Parcel (Spec Device Posted listPrice)
open R67.Parcel.Dispatch (result Cut)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
variable (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial) (hm : Ready m x M)
include hg hf hy hu

theorem mark (hs : Ready m x bs) :
    Ready m x (fun i => marker (g i) (f i) (Y i) (U i) C (bs i)) := by
  apply Ready.headOpt
  apply hs.views.reverse.concatMap
  intro J j y r t ht _
  have a := hg.via r
  have b := hy.via r
  have c := hu.via r
  have d := hf.via r
  have hq := quotes a d b c C ht.proj2
  have hw := primitive a d b C ht.proj1.proj1 ht.proj1.proj2 hq
  exact ((failing hw c).mapOpt _ (fun s _ hj _ => (ht.via s).zip hj)).someList
include hm

theorem firstAlert :
    Ready m x (fun i => alertIndex (g i) (f i) (Y i) (U i) C (M i)) := by
  apply Ready.headOpt
  apply Ready.serial
  apply (keys hm).keep
  intro J j y r k hk _
  have hz := names (hm.via r) (hy.via r) C hk
  have he := mark (hg.via r) (hf.via r) (hy.via r) (hu.via r) C (lineup hz (hy.via r) C)
  apply he.singleOpt.iff
  intro i
  dsimp only [decks]
  rw [R67.Net.Band.Desk.memo_at _ _ (mem_serial.mpr (mem_univ _)),compute_eq,marker_maps,Option.isSome_map]

theorem posted (ho : Ready m x opt) :
    Ready m x (fun i => each (g i) (f i) (Y i) (U i) C (M i) (opt i)) := by
  apply ho.byOption
  · intro J j y r he
    exact ((Ready.fixed (m ∘ j) y (0:ℚ)).zip ((directTable hg).via r)).change
      fun i => by rw [he];rfl
  intro J j y r k hk he
  have hq := quotePage (hg.via r) (hf.via r) (hy.via r) (hu.via r) C (hm.via r) hk
  exact ((top (names (hm.via r) (hy.via r) C hk) (hy.via r) C).zip hq).change
    fun i => by rw [he];rfl
omit hf hy hu hm in
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem rateFor {p : ∀ i,Posted (V i)} (hp : Ready m x p) (hv : Ready m x v) :
    Ready m x (fun i => listPrice (v i) (p i)) :=
  (hp.proj2.cell hg.points hg.points hv.proj1 hv.proj2).add
    ((Ready.fixed _ _ (2:ℚ)).mul hp.proj1)

theorem favorite (hv : Ready m x v) :
    Ready m x (fun i => preferred (g i) (f i) (Y i) (U i) C (M i) (v i)) := by
  apply (keys hm).option.serial.cheapest _ (Ready.none ..)
  intro J j y r o ho
  have h := hg.via r
  exact rateFor h (posted h (hf.via r) (hy.via r) (hu.via r) C (hm.via r) ho) (hv.via r)

theorem booked (hv : Ready m x v) :
    Ready m x (fun i => bookRow (g i) (f i) (Y i) (U i) C (M i) (v i)) :=
  posted hg hf hy hu C hm (favorite hg hf hy hu C hm hv)

theorem amount :
    CanCall m x (fun i => Dispatch.amount (g i) (f i) (Y i) (U i) C (M i)) := by
  intro J j y r v hv
  have h := hg.via r
  have he := booked h (hf.via r) (hy.via r) (hu.via r) C (hm.via r) hv
  exact (h.can h.edges hv.proj1 hv.proj2).ite (rateFor h he hv) (Ready.fixed ..)

theorem weight :
    CanCall m x (fun i => Dispatch.weight (g i) (f i) (Y i) (U i) C (M i)) :=
  fun ⦃_ _ _⦄ r _ hv =>
    (booked (hg.via r) (hf.via r) (hy.via r) (hu.via r) C (hm.via r) hv).proj1
end
end R65.Supply.Cost