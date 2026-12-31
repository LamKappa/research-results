import RP.SF165.Supply.TimeStack

/-! The deterministic interpreter has bounded working records and uses
the verified number of steps for each winning or losing request. -/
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
variable {A A' : ∀ i,Sale.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,R67.Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,R67.Parcel.Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem smallJob (hg : Given m x g) (hm : Ready m x M) :
    Capped m x (fun i (t : Job (V i) (T i)) => Road.fits (M i) t) := by
  have hv := Capped.uni hg.points
  have hh := hm.subsets
  have hu := hh.pair hh
  have hb := hu.list hm.setSize
  have ht := hu.pair hb
  have hn := Capped.nat (x:=x) (m:=m) (((Small.const _ 2).mul hm.setSize).add (Small.const _ 1))
  have hp := hv.pair hv
  have hc := hv.pair (hv.pair (hv.pair hn))
  apply ((hb.pair hp).sum ((ht.pair hp).sum ((ht.pair hc).sum (hh.pair (Capped.field hg.points))))).shrink
  intro i j h
  rcases j with ⟨r,x,y⟩|⟨s,x,y⟩|⟨s,x,y,v,n⟩|L
  · exact ⟨h,trivial,trivial⟩
  · exact ⟨h,trivial,trivial⟩
  · change good (M i) s ∧ _ at h
    exact ⟨h.1,trivial,trivial,trivial,h.2⟩
  exact ⟨h,trivial⟩

omit [∀ i,DecidableEq (V i)] in
theorem smallRecord (hg : Given m x g) (hm : Ready m x M)
    (f : ∀ i,T i → Menu (D i)) (S : ∀ i,Finset (V i)) :
    Capped m x (fun i (p : Sale.Prefix (g i) (f i) (S i)) => p.claims ⊆ M i) := by
  have ha := (hm.productSet hg.names.option).subsets
  apply (((Capped.field hg.edges).pair (hm.subsets.pair ha))).ofCode
    (f:=fun _ p => (p.material,p.claims,Sale.record p)) (fun _ _ => rfl)
  intro i p h
  refine ⟨trivial,h,?_⟩
  intro v hv
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
  exact mem_product.mpr ⟨h ht,mem_univ _⟩

omit [∀ i,DecidableEq (V i)] in
theorem smallFrame (hg : Given m x g) (hm : Ready m x M)
    (f : ∀ i,T i → Menu (D i)) (S : ∀ i,Finset (V i))
    (hn : Small (fun i => (m i).size (x i)) num) :
    Capped m x (fun i (p : Frame (g i) (f i) (S i)) => Road.stable (M i) (num i) p) :=
  (smallRecord hg hm f S).pair ((smallJob hg hm).list hn)

theorem rate (hn : Meter m x num) (C : Dial) :
    Meter m x (fun i => Road.clock C (num i)) :=
  (((((Meter.fixed m x 2).mul hn).add (Meter.fixed _ _ 1)).mul
    (Meter.fixed _ _ (lengthBound C+2))).add (Meter.fixed _ _ 1)).add (Meter.fixed _ _ 1)

theorem Controller.walk (h : Controller m x g f Y U C)
    (hs : Ready m x S) (hm : Ready m x M)
    (hw : Ready m x A) (hb : Ready m x bag)
    (hz : ∀ i,(A i).claims ⊆ M i) (he : ∀ i,∀ a ∈ bag i,fits (M i) a)
    (hn : Meter m x num) :
    Ready m x (fun i => (Road.next (Y i) (U i) C)^[num i] (A i,bag i)) := by
  have hl := hb.lengthBound.add (hn.small.mul (Small.const _ (stepSize C)))
  apply (smallFrame h.graph hm f S hl).cycle hn (hw.zip hb)
  · intro i t ht
    have hh : stable (M i) (bag i).length (A i,bag i) := ⟨hz i,le_rfl,he i⟩
    exact (hh.steps (Y i) (U i) C t).pad (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
  exact fun r _ p _ => (h.via r).tick (hs.via r) p

theorem Controller.resolve (h : Controller m x g f Y U C)
    (hs : Ready m x S) (hm : Ready m x M)
    (hw : Ready m x A) (hb : Ready m x bag)
    (hz : ∀ i,(A i).claims ⊆ M i) (he : ∀ i,∀ a ∈ bag i,fits (M i) a)
    (hn : Meter m x num) (hr : ∀ i,Road.Runs (Y i) (U i) C (A i) (bag i) (A' i) (num i)) :
    Ready m x A' :=
  (h.walk hs hm hw hb hz he hn).proj1.change fun i => by rw [(hr i).finish le_rfl]
omit [(i : I) → DecidableEq (T i)] in
theorem overhead (hm : Ready m x M) (C : Dial) :
    Meter m x (fun i => Dispatch.overhead C (M i)) :=
  (Meter.fixed _ _ (Bucket.lengthBound C)).mul ((Meter.fixed _ _ 3).mul hm.amount)
omit [(i : I) → DecidableEq (T i)] in
theorem issue (hm : Ready m x M) (C : Dial) :
    Meter m x (fun i => Road.issue C (M i)) :=
  let o := overhead hm C
  let b := (Meter.fixed _ _ (Bucket.lengthBound C)).add (o.mul ((Meter.fixed _ _ 1).add hm.amount))
  ((b.mul (rate hm.amount C)).add (Meter.fixed _ _ (Bucket.lengthBound C))).add (Meter.fixed _ _ 1)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
omit [(i : I) → DecidableEq (T i)] in
theorem permit (hg : Given m x g) (hm : Ready m x M) (C : Dial) :
    Meter m x (fun i => Road.permit (V i) C (M i)) :=
  let o := overhead hm C
  ((Meter.fixed _ _ 1).add o).add (o.mul (hg.points.amount.add hm.amount))

omit [∀ i,QCode (V i)] [∀ i,Fintype (V i)] [∀ i,Fintype (D i)] [∀ i,Fintype (E i)] in
theorem repin (hw : Ready m x A) (a : ∀ i,V i) :
    Ready m x (fun i => (A i).introduce (a i)) := hw
namespace Controller
variable (h : Controller m x g f Y U C) (hm : Ready m x M)
include h hm
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem lineup (hk : Ready m x keyOf) :
    Ready m x (fun i => listed C (Y i) (M i) (keyOf i)) :=
  Cost.lineup (Cost.names hm h.rates C hk) h.rates C
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem chosen (ho : Ready m x opt) :
    Ready m x (fun i => Road.chosen C (Y i) (M i) (opt i)) :=
  (ho.mapOpt _ (fun r _ hk _ => (h.via r).lineup (hm.via r) hk)).fromOption (Ready.nil ..)

theorem runOnce (hs : Ready m x S) (hw : Ready m x A) (hz : ∀ i,(A i).claims ⊆ M i)
    (hbs : Ready m x bs) (hc : ∀ i,bounded (M i) (bs i))
    (ha : Ready m x a) (hb : Ready m x b) (hn : Meter m x num)
    (he : ∀ i,(mainJob (Y i) (U i) C (bs i) (a i) (b i) (A i)).ticks ≤ num i) :
    Ready m x (fun i => (mainJob (Y i) (U i) C (bs i) (a i) (b i) (A i)).out) := by
  refine h.resolve hs hm hw (send hbs ha hb).unit hz ?_ (hn.mul (rate hm.amount C)) ?_
  · intro i a ht
    rw [List.mem_singleton.mp ht];exact hc i
  intro i
  have e := executes (g i) (f i) (Y i) (U i) C (hc i).2 (a i) (b i) (A i)
  exact e.more (Nat.mul_le_mul_right _ (he i))

theorem departure (hs : Ready m x S) (hw : Ready m x A) (hz : ∀ i,(A i).claims ⊆ M i)
    (hv : Ready m x v) (hj : ∀ i,(g i).walk univ (v i).1 (v i).2)
    (hy : ∀ i,∀ t ∈ M i,0 < Y i t)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C (M i)) :
    Ready m x (fun i => (depart (sendBy (g i) (f i) (Y i) (U i) C (M i)) (v i) (A i)).out) := by
  have ht := favorite h.graph h.pouch h.rates h.prizes C hm hv
  have hr := h.chosen hm ht
  have he (i) := (admits (hy i) (hc i) (A i) (hz i) (v:=v i) (hj i)).2
  have hd (i) : depart (sendBy (g i) (f i) (Y i) (U i) C (M i)) (v i) (A i) =
      mainJob (Y i) (U i) C (Road.chosen C (Y i) (M i)
        (preferred (g i) (f i) (Y i) (U i) C (M i) (v i))) (v i).1 (v i).2
        ((A i).introduce (v i).1) := by rw [depart,sendBy,chosen_fn];rfl
  exact (h.runOnce hm (hv.proj1.insert hs) (repin hw _) hz hr (fun _ => chosen_ok ..)
    hv.proj1 hv.proj2 (permit h.graph hm C) (fun i => by rw [← hd];exact he i)).change
      fun i => by rw [hd]
end Controller
namespace Controller
variable (h : Controller m x g f Y U C)
include h

theorem alertId (hm : Ready m x M) :
    Ready m x (fun i => alertIndex (g i) (f i) (Y i) (U i) C (M i)) :=
  firstAlert h.graph h.pouch h.rates h.prizes C hm

theorem earlyTicket (hm : Ready m x M)
    {w : ∀ i,Marker (V i) (T i)} (hw : Ready m x w) (hc : ∀ i,bounded (M i) (bs i))
    (he : ∀ i,marker (g i) (f i) (Y i) (U i) C (bs i)=some (w i))
    (hk : ∀ i,(ticket (g i) (f i) (Y i) (U i) C (w i)).ticks ≤ firstBudget C (M i)) :
    Ready m x (fun i => delivery (ticket (g i) (f i) (Y i) (U i) C (w i))) := by
  let H := fun i => ({(w i).2.1} : Finset (V i))
  let R := fun i => redeem (g i) (f i) (Y i) (U i) C (w i).1 (w i).2 (H i)
    (beginAt (g i) (f i) (H i))
  have ht (i) := ticket_runs (he i) (hc i) (hk i)
  have hr : Ready m x (fun i => (R i).out) :=
    h.resolve hw.proj2.proj1.singleton hm (beginHere m x g f H)
      (h.unpack hw.proj1 hw.proj2) (fun _ => empty_subset _) (fun i => (ht i).1)
        (issue hm C) (fun i => (ht i).2)
  exact ((material hr).zip (redeemed hr)).change fun i => by rw [ticket_eq];rfl

theorem first (hm : Ready m x M) (hk : Ready m x keyOf)
    (hy : ∀ i,∀ t ∈ M i,0 < Y i t) :
    Ready m x (fun i =>
      (decks (g i) (f i) (Y i) (U i) C (M i) (keyOf i)).first.map Road.delivery) := by
  have ht := Cost.mark h.graph h.pouch h.rates h.prizes C (h.lineup hm hk)
  have hu := ht.mapOpt (fun i t => delivery (ticket (g i) (f i) (Y i) (U i) C t))
    (fun r _ hw he => (h.via r).earlyTicket (hm.via r) hw
      (fun _ => listed_ok ..) he (fun i => early (hy _) (he i)))
  exact hu.change fun _ => by rw [listed_layers,marker_maps,Option.map_map];rfl
end Controller
end
end R65.Supply.Cost