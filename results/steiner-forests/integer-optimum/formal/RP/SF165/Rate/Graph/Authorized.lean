import RP.SF165.Rate.Graph.RootQuotes
import RP.SF165.Rate.Graph.DoubleQuote
import RP.SF165.Rate.Graph.TripleQuote
import RP.SF165.Rate.Graph.Trading

/-! C18 quota, §3. The card is constructed from the actual routing and
a pair of full-word sets. There is one choice of all complementary
ports, fixed before any price threshold, for every local conclusion. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r e f : E}
  {G : Ends X ↥A} {h i j k : ↥A} {W : Submodule Bit (Mask D)}
  {p : Selection G h} {x y z : Mask D} {Ask : Mask D → Prop}

variable {ask I sp : Finset (Mask D)}

theorem View.commission (a : View F s R r A G h)
    (W : Submodule Bit (Mask D)) (hh : s r ∈ I)
    (hq : faithful (clip R) (rows id I)) (ha : ask ⊆ I)
    (ho : ∀ i ∈ ask,∀ j ∈ ask,i+j ≠ s r) :
    ∃ p : Selection G h,Orders G (labels R s A) h W (requests R ask) p :=
  a.orders (hq.sub (rows_mono id (insert_subset hh ha))) ho

variable [Fintype D]

theorem View.charter (a : View F s R r A G h)
    (sp : Finset (Mask D)) (ho : Orders G (labels R s A) h
      (baseSpace R (sponsors R s r A h sp)) (requests R ask) p) :
    Ledger.Charter F s R (labels R s A h) sp ask
      (listing G R s h (baseSpace R (sponsors R s r A h sp)) p) := by
  let W := baseSpace R (sponsors R s r A h sp)
  have hw : labels R s A h ∈ W := (a.published sp).root
  refine ⟨hw,zero_mem W,fun _ _ he => stable hw he,?_,listing_nonneg a W p,listing_zero a W p,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi hx
    exact row_mem (clip R) (show i ∈ sponsors R s r A h sp from
      mem_insert_of_mem (mem_filter.mpr ⟨hi,hx⟩))
  · intro e _ x hn
    change (1:ℚ)/2 ≤ 1-tariff G R s h x
    linarith only [a.tariff_other hn]
  · intro e he x hn
    exact a.outside_word hw p (a.from_edge he) hn
  · intro e he f hf x y heq
    exact a.anchored sp p (a.from_edge he) (a.from_edge hf) heq
  · exact fun _ _ hx hy he hn => a.paired hw p hx hy he hn
  · intro e he f hf x y hn hx hy
    exact a.proxy_quote p (a.from_edge he) (a.from_edge hf) hn hx hy
  · intro z hz hn e he f hf x y hs hx hy
    exact a.quote_double hw ho hz hn he hf hs hx hy
  intro i hi j hj k hk x y z hx hy hz h₁ h₂ h₃ he
  exact a.triple_quote hw ho ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ⟨k,hk,rfl⟩ hx hy hz h₁ h₂ h₃ he

theorem View.closed_card {V : Type} [Fintype X] {g : Net V E D} {P : Finset E}
    {fee : Mask D → ℚ} {w : E → ℚ} {L : ℚ}
    (a : View F s R r A G h) (hr : g.Routing P F s)
    (hh : s r ∈ I) (hq : faithful (clip R) (rows id I)) (hs : sp ⊆ I) (ha : ask ⊆ I)
    (ho : ∀ i ∈ ask,∀ j ∈ ask,i+j ≠ s r) (hf : ∀ i ∈ I,0 ≤ fee i)
    (hw : ∀ e ∈ F,0 ≤ w e) (hc : Ceiling F s R I fee w L) :
    ∃ c, Ledger.Charter F s R (clip R (s r)) sp ask c ∧ Ledger.Trading F s R (s r) I fee w L c := by
  let W := baseSpace R (sponsors R s r A h sp)
  obtain ⟨p,hu⟩ := a.commission W hh hq ha ho
  refine ⟨listing G R s h W p,?_,a.trading hr hh (a.published sp)
    (sponsors_sub R A h hh hs) hq hf hw hc p hu.placed⟩
  rw [←a.anchor]
  exact a.charter sp hu

theorem authorized : Ledger.Authorized := by
  intro V E D fv fd dv de dd g P F s R H I sp ask fee w L
    hm hr hh ht hn hq hs _ ha ho hf hw hc
  obtain ⟨r,hF,rfl⟩ := ht
  have hp : r ∈ pool R F s := in_pool.mpr ⟨hF,hn⟩
  obtain ⟨A,X,fx,dx,G,h,a⟩ := view hm hr hp
  exact a.closed_card hr hh hq hs ha ho hf hw hc

end
end R65.Rate.Graph
