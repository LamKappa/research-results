import RP.SF167.TimeFlatPrice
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
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket


omit [(i : I) → DecidableEq (D i)] in
theorem Given.directTable (hg : Given m x g) :
    Ready m x (fun i => Parcel.direct (g i)) :=
  hg.points.square hg.points _ (fun r _ _ ha hb => (hg.via r).direct ha hb)

theorem Ready.setChart {S : I → Finset ℚ} (hs : Ready m x S) :
    ∃ c : I → Chart,Small (fun i => m.size (x i)) (fun i => (c i).bits) ∧
    ∀ i a,a ∈ S i → (c i).accepts m a := by
  choose c he h using (fun i => Chart.common m (word ((S i).serial)))
  exact ⟨c,hs.serial.space.mono he,fun i a ha => h i _ (Chart.unwrap_item
    (a:=a) (mem_serial.mpr ha) List.mem_cons_self)⟩

omit [(i : I) → DecidableEq (T i)] in
omit [(i : I) → DecidableEq (D i)] in
theorem Given.priceChart (hg : Given m x g) (hm : Ready m x M)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial) :
    ∃ d : I → Chart,Small (fun i => m.size (x i)) (fun i => (d i).bits) ∧
      ∀ i,Road.Inputs (d i) m (g i) C (Y i) (U i) (M i) := by
  obtain ⟨d,hd,h⟩ := hg.directTable.chart
  let A := fun i a => 4*(C.lamp.radius*Y i a)
  let B := fun i => allowanceRate (Y i)
  have ha := hm.mapSet A (fun r a he =>
    (Ready.fixed _ _ (4:ℚ)).mul ((Ready.fixed _ _ C.lamp.radius).mul (hy r a he)))
  have hb := hm.mapSet B (fun r a he => hy.allowance r a he)
  have hc := hm.mapSet U (fun r a he => hu r a he)
  obtain ⟨e,he,k⟩ := ((ha.union hb).union hc).setChart
  refine ⟨fun i => (d i).combine (e i),hd.add he,fun i =>
    ⟨fun _ _ => (h i _ _).lift1 _,?_,?_,?_⟩⟩
  · exact fun a h => (k i _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ h)))).lift2 _
  · exact fun a h => (k i _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h)))).lift2 _
  · exact fun a h => (k i _ (mem_union_right _ (mem_image_of_mem _ h))).lift2 _

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.setSize (hm : Ready m x M) :
    Small (fun i => m.size (x i)) (fun i => (M i).card) :=
  hm.serial.lengthBound.mono fun _ => (length_serial _).ge

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.subsets (hm : Ready m x M) :
    Capped m x (fun i (A : Finset (T i)) => A ⊆ M i) :=
  ((Capped.items hm).sets hm.setSize).shrink fun _ _ h =>
    ⟨card_le_card h,fun _ e => h e⟩

end Tempo
