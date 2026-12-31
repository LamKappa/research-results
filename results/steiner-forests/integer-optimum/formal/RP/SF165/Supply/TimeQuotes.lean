import RP.SF165.Supply.TimeArcs
import RP.SF165.Supply.TimePrice

/-! Explicit price grids for the entire sequence of public bands.
The height chart charges every replacement reduction as a possible operand. -/
namespace R65.Supply.Road
open Finset R67
open Sale Sale.Bucket
open Tempo (trail minimum_set)
noncomputable section
open scoped Classical
def lowBand {T : Type} (C : Dial) (p : T → ℚ) (S : Finset T) :=
  S.filter fun a => p a ≤ Bucket.gap C * ((firstMin id (S.image p).serial).getD 0)

def deeper {T : Type} [DecidableEq T] (C : Dial) (p : T → ℚ) (S : Finset T) :=
  S \ lowBand C p S

def score {T : Type} [DecidableEq T] (C : Dial) (p : T → ℚ) (a : T)
    (S : Finset T) (r : ℕ) := if S.Nonempty then
    if a ∈ lowBand C p S then 0 else r+1 else 0

theorem score_le {T : Type} [DecidableEq T] (C : Dial) (p : T → ℚ) (a : T)
    (l : List (Finset T)) : l.foldr (score C p a) 0 ≤ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.foldr_cons,score,List.length_cons]
    split_ifs <;> omega

theorem earns {T : Type} [DecidableEq T] (C : Dial) (p : T → ℚ) (a : T)
    (n : ℕ) (S : Finset T) :
    (trail (deeper C p) n S).foldr (score C p a) 0=Dispatch.labels C p n S a := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [trail,List.foldr_cons,ih,score,Dispatch.labels]
    by_cases hs : S.Nonempty
    · rw [ite_eq_left hs,dite_eq_left hs]
      simp only [deeper,lowBand,minimum_set _ (hs.image p)]
    rw [ite_eq_right hs,dite_eq_right hs]
end
end R65.Supply.Road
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
theorem routeList {W : ∀ i,Finset (Spec (V i) (T i))}
    (hv : Ready m x (fun i => (univ:Finset (V i)))) (hw : Ready m x W)
    (hu : CanCall m x U) (hy : CanCall m x Y) (C : Dial) (hm : Ready m x M)
    (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => result (R67.Parcel.device (W i) (U i) (allowanceRate (Y i)))
      (Bucket.window C) (2*(M i).card+1) (a i) (b i)) :=
  ((hu.device (allowance hy) W).path hv hw.members (Bucket.window C) hm.ticks ha hb).change fun i =>
    by rw [tick_count]
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem failing {W : ∀ i, Finset (Spec (V i) (T i))}
    (hw : Ready m x W) (hu : CanCall m x U) :
    Ready m x (fun i => Dispatch.failing (U i) (W i)) :=
  (hw.keep _ (fun s _ hz _ =>
    hz.proj2.proj2.proj2.ratLt (hz.proj2.proj2.proj1.setSum _ fun p v hv _ =>
      (hu.via s) p v hv))).serial.headOpt

theorem nextPrice (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial)
    (hl : Ready m x L) (hm : Ready m x M) (hq : Ready m x q) :
    Ready m x (fun i => nextQuote (g i) (f i) (L i) (M i) (q i) (Y i) (U i) C) := by
  let W := fun i => Bucket.primitive (g i) (f i) (Y i) C (L i) (M i) (q i)
  have hw : Ready m x W := primitive hg hf hy C hl hm hq
  let Z := fun i => R67.Parcel.device (W i) (U i) (allowanceRate (Y i))
  have hd : Circuit m x Z := hu.device (allowance hy) W
  let p := fun i (a b : V i) => (Z i).fee (result (Z i) (Bucket.window C) (2*(M i).card+1) a b)
  have ht := hg.points.square hg.points p (fun r _ _ ha hb =>
    hd.fee r _ (routeList (hg.points.via r) (hw.via r)
      (hu.via r) (hy.via r) C (hm.via r) ha hb))
  apply ht.change
  intro i
  simp only [nextQuote]
  rw [R67.Net.Band.Desk.square_eq (by simp)]

omit [∀ i,DecidableEq (D i)] in
theorem directTable (hg : Given m x g) : Ready m x (fun i => Sale.direct (g i)) :=
  hg.points.square hg.points _ (fun r _ _ ha hb => direct (hg.via r) ha hb)

omit [∀ i,DecidableEq (T i)] [∀ i,DecidableEq (D i)] in
theorem priceChart (hg : Given m x g) (hf : CanCall m x f) (hm : Ready m x M)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial) :
    ∃ d : I → Chart,Small (fun i => (m i).size (x i)) (fun i => (d i).bits) ∧
      ∀ i,Road.Inputs (d i) (m i) (g i) C (f i) (Y i) (U i) (M i) := by
  obtain ⟨d,hd,h⟩ := (directTable hg).chart
  let A := fun i a => 4*(C.lamp.radius*Y i a)
  let B := fun i => allowanceRate (Y i)
  let R := fun i a => (f i a).reduction
  have ha := hm.mapSet A (fun r a he =>
    (Ready.fixed _ _ (4:ℚ)).mul ((Ready.fixed _ _ C.lamp.radius).mul (hy r a he)))
  have hb := hm.mapSet B (fun r a he => allowance hy r a he)
  have hc := hm.mapSet U (fun r a he => hu r a he)
  have hr := hm.mapSet R (fun r a he => (readMenu (hf r a he)).proj2.proj2)
  obtain ⟨e,he,k⟩ := ((ha.union hb).union (hc.union hr)).setChart
  refine ⟨fun i => (d i).combine (e i),hd.add he,fun i =>
    ⟨fun _ _ => (h i _ _).lift1 _,?_,?_,?_,?_⟩⟩
  · exact fun a h => (k i _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ h)))).lift2 _
  · exact fun a h => (k i _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h)))).lift2 _
  · exact fun a h => (k i _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h)))).lift2 _
  · exact fun a h => (k i _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h)))).lift2 _

theorem below (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Dispatch.below C (Y i) (M i)) := by
  have ha := hm.mapSet (fun i => Dispatch.lower (Y i) (M i)) (fun u a ha =>
    (hm.via u).keep _ (fun s _ hb _ => (hy (u.comp s) _ hb).ratLe ((hy u _ ha).via s)))
  have hz : Ready m x (fun i => Dispatch.cuts C (Y i) (M i)) := by
    apply ha.keep
    intro J j y u K hk _
    have hs := hm.via u
    apply (hk.strict hs).and
    apply hk.forAll
    intro H h x' v a hp _
    apply ((hs.diff hk).via v).forAll
    intro X x z w b hr _
    exact ((Ready.fixed _ z (Bucket.gap C)).mul
      (hy ((u.comp v).comp w) _ (hp.via w))).ratLe (hy ((u.comp v).comp w) _ hr)
  exact hz.biUnion (fun _ => id) (fun _ _ h _ => h)
open Road
omit [(i : I) → DecidableEq (T i)] in
theorem lowBand (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Road.lowBand C (Y i) (M i)) := by
  have hh := (hm.mapSet Y (fun u a h => hy u a h)).serial
  have hv := (hh.least (f:=fun _ => id) fun ⦃_ _ _⦄ _ _ h => h).fromOption (Ready.fixed _ _ 0)
  exact hm.keep _ fun u _ ha _ =>
    (hy u _ ha).ratLe ((Ready.fixed _ _ (Bucket.gap C)).mul (hv.via u))

theorem label (hm : Ready m x M) (hy : CanCall m x Y)
    (C : Dial) (hi : Ready m x i₀) :
    Ready m x (fun i => Dispatch.labels C (Y i) (M i).card (M i) (i₀ i)) := by
  have ht := hm.subsets.trail (f:=fun i => deeper C (Y i)) hm.serial hm
    (fun _ => Subset.rfl) (fun _ _ h => Subset.trans sdiff_subset h)
    (fun r _ hs _ => hs.diff (lowBand hs (hy.via r) C))
  have hs := (Capped.nat (m:=m) (x:=x) ht.lengthBound).tame
    (f:=fun i => score C (Y i) (i₀ i)) (v:=fun _ => 0)
    (fun i t he => (score_le ..).trans he.length_le)
  refine (ht.induct (Ready.fixed m x 0) hs ?_).change ?_
  · intro J j y u S z hs hz _
    exact hs.inhabited.ite (((hi.via u).setMem (lowBand hs (hy.via u) C)).ite
      (Ready.fixed ..) (hz.addNat (Ready.fixed ..))) (Ready.fixed ..)
  intro i
  rw [earns,length_serial]
theorem keys (hm : Ready m x M) :
    Ready m x (fun i => (univ : Finset (Bucket.key (M i)))) :=
  hm.members.universeProd (Ready.fixed _ _ (univ:Finset (Fin Bucket.shifts)))

theorem names (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial)
    {k : ∀ i,Bucket.key (M i)} (hk : Ready m x k) :
    Ready m x (fun i => Bucket.names (Y i) (M i)
      (Dispatch.labels C (Y i) (M i).card (M i)) (k i)) := by
  have h := hy.atValue hk.proj1.coerce
  apply hm.keep
  intro J j y r a ha _
  have ht := label (hm.via r) (hy.via r) C ha
  refine ((hy r a ha).ratLe (h.via r)).and
    (Ready.remainder ((hm.serial.range.via r).change (fun _ => congrArg List.range
      (length_serial _))) ht (hk.proj2.via r) ?_).neg
  intro i
  rw [← earns]
  exact (score_le ..).trans (trail_length ..).le
theorem lineup (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Road.lineup C (Y i) (M i).card (M i)) := by
  have ht := hm.subsets.trail (f:=fun i => Dispatch.below C (Y i)) hm.serial hm
    (fun _ => Subset.rfl) (fun _ _ h => (lower_subset ..).trans h)
    (fun r _ hs _ => below hs (hy.via r) C)
  have hz := ht.filter (fun _ S => S≠∅) (fun _ _ h _ => h.ne (Ready.vac ..))
  have hu := hz.map (fun i => Road.layer C (Y i)) (fun u _ hs _ =>
    (below hs (hy.via u) C).zip (hs.diff (below hs (hy.via u) C)))
  exact hu.change fun i => by rw [length_serial]; rfl

theorem quotes (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial) (hs : Ready m x bs) :
    Ready m x (fun i => Road.quotes (g i) (f i) (Y i) (U i) C (bs i)) := by
  obtain ⟨X,hx,he⟩ := hs.container
  obtain ⟨d,hd,h⟩ := priceChart hg hf hx hy hu C
  let D := fun i => (d i).grow ((bs i).length*sweepCost C (X i).card)
  have hh : Small (fun i => (m i).size (x i)) (fun i => (D i).bits) :=
    hd.add ((Small.const _ 2).mul (hs.lengthBound.mul
      ((((Small.const _ 2).mul hx.setSize).add (Small.const _ 1)).mul (Small.const _ (units C)))))
  have hp := Capped.table hg.points (Capped.table hg.points (Capped.chart hh))
  have ht := hp.tame (l:=bs) (f:=fun i => rollPrice (g i) (f i) (Y i) (U i) C)
    (v:=fun i => Sale.direct (g i)) (fun i t e a b =>
      ((h i).running ((he i).rest e.subset) a b).weaken
        (Nat.mul_le_mul_right _ e.length_le))
  exact hs.induct (directTable hg) ht (fun r _ _ ha hb _ => nextPrice (hg.via r)
    (hf.via r) (hy.via r) (hu.via r) C ha.proj1 ha.proj2 hb)

theorem quotePage (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial)
    (hm : Ready m x M) (hk : Ready m x keyOf) :
    Ready m x (fun i => (decks (g i) (f i) (Y i) (U i) C (M i) (keyOf i)).cost) := by
  apply (quotes hg hf hy hu C (lineup (names hm hy C hk) hy C)).change
  intro i
  dsimp only [decks]
  rw [R67.Net.Band.Desk.memo_at _ _ (mem_serial.mpr (mem_univ _)),compute_eq,fees_layers]
end
end R65.Supply.Cost