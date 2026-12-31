import RP.SF167.TimeQuotes
import RP.SF167.SyncQuote

/-! Scripts -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
namespace Given

theorem plans (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) (hs : Ready m x S)
    (n : ℕ) : Ready m x (fun i => Net.Band.plans (g i) (P i) (q i) n (S i)) := by
  induction n generalizing I with
  | zero => exact (hs.zip (Ready.fixed m x (0:ℚ))).singleton
  | succ n ih =>
    simp only [Net.Band.plans]
    apply (hs.zip (Ready.fixed m x (0:ℚ))).insert
    apply (hg.points.universeProd hg.points).biUnion
    intro J j y r a ha _
    have hu := hg.via r
    have ht := hs.via r
    have hh := ha.proj1.setMem ht
    have hd := hu.walk (hp.via r) ha.proj1 ha.proj2
    have he := ih hu (hp.via r) (hq.via r) (ha.proj2.insert ht)
    have hv := (hq.via r).cell hu.points hu.points ha.proj1 ha.proj2
    exact (hh.and hd).ite (he.image _ (fun u _ hb _ =>
      hb.proj1.zip ((hv.via u).add hb.proj2))) (Ready.vac ..)

theorem scripts (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) (hs : Ready m x S)
    (n : ℕ) : Ready m x (fun i => Desk.scripts (g i) (P i) (q i) n (S i)) := by
  induction n generalizing I with
  | zero => exact ((hs.zip (Ready.fixed m x (0:ℚ))).zip (Ready.nil ..)).singleton
  | succ n ih =>
    simp only [Desk.scripts]
    apply ((hs.zip (Ready.fixed m x (0:ℚ))).zip (Ready.nil m x (fun i => V i × V i))).insert
    apply (hg.points.universeProd hg.points).biUnion
    intro J j y r a ha _
    have hu := hg.via r
    have ht := hs.via r
    have hh := ha.proj1.setMem ht
    have hd := hu.can (hp.via r) ha.proj1 ha.proj2
    have he := ih hu (hp.via r) (hq.via r) (ha.proj2.insert ht)
    have hv := (hq.via r).cell hu.points hu.points ha.proj1 ha.proj2
    exact (hh.and hd).ite (he.image _ (fun u _ hb _ =>
      (hb.proj1.proj1.zip ((hv.via u).add hb.proj1.proj2)).zip ((ha.via u).cons hb.proj2)))
      (Ready.vac ..)
omit [(i : I) → DecidableEq (D i)] in
theorem joint (hg : Given m x g) (hq : Ready m x q) (hr : Ready m x r) :
    Ready m x (fun i => jointPrice (g i) (q i) (r i)) :=
  hg.points.square hg.points _ (fun j _ _ ha hb =>
    let h := hg.via j
    (h.direct ha hb).ratMin (((hq.via j).cell h.points h.points ha hb).add (hr.via j)))
omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (T i)] in
theorem inputs (hg : Given m x g) (hf : CanCall m x f) (hi : Ready m x i₀) (w : R67.Width) :
    Ready m x (fun i => (g i).ask (f i (i₀ i) w)) :=
  hg.ask.atValue ((reserve m x).readTable (hf.atValue hi) (Ready.fixed _ _ w))
omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (T i)] in
theorem witnessed (hg : Given m x g) (hf : CanCall m x f)
    (hb : Ready m x B) (hs : Ready m x S) :
    Judge m x (fun i => Parcel.witnessed (g i) (f i) (B i) (S i)) := by
  apply hb.forAll
  intro J j y r a ha _
  apply Judge.allFixed
  intro w
  have hp := (hg.via r).inputs (hf.via r) ha w
  exact (hp.proj1.setMem (hs.via r)).and (hp.proj2.setMem (hs.via r))
omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem admitPair (hg : Given m x g) (hf : CanCall m x f)
    (ht : Ready m x t) (ha : Ready m x a) (hb : Ready m x b) (hz : Ready m x B)
    {v : ∀ i,Finset (V i) × ℚ} (hv : Ready m x v) :
    Judge m x (fun i => Parcel.admissible (g i) (f i) (t i) (a i) (b i) (B i) (v i)) := by
  apply Judge.and (hb.setMem hv.proj1)
  apply Judge.and (hg.witnessed hf hz hv.proj1)
  apply Judge.and
  · apply hz.forAll
    intro J j y r u hu _
    have h := hg.via r
    have hd := (h.inputs (hf.via r) hu center).proj1
    exact ((h.direct (ha.via r) hd).ratLe (ht.via r)).and (h.walk h.edges (ha.via r) hd)
  apply hz.forAll
  intro J j y r u hu _
  have h := hg.via r
  have hd := (h.inputs (hf.via r) hu center).proj1
  exact ((h.direct hd (hb.via r)).ratLe (ht.via r)).and (h.walk h.edges hd (hb.via r))
end Given
end Tempo.Joint

/-! Primitives -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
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
namespace Given

theorem items (hg : Given m x g) (hf : CanCall m x f) (hm : Ready m x M)
    (hq : Ready m x q) (hr : Ready m x r) (ht : Ready m x t) (k n : ℕ) :
    Ready m x (fun i => pieces (g i) (f i) (M i) (q i) (r i) (t i) k n) := by
  apply (hg.points.productSet (hg.points.productSet (hm.picks k))).biUnion
  intro J j y u o ho _
  have h := hg.via u
  have hl := h.plans h.edges ((hg.joint hq hr).via u) ho.proj1.singleton n
  have hx := hl.keep (fun i => admissible (g (j i)) (f (j i)) (t (j i)) (o i).1
      (o i).2.1 (o i).2.2) (fun v _ hz _ =>
    ((hg.via u).via v).admitPair (hf.via (u.comp v)) (ht.via (u.comp v))
      (ho.proj1.via v) (ho.proj2.proj1.via v) (ho.proj2.proj2.via v) hz)
  exact hx.image _ fun v _ hz _ => (ho.proj1.via v).zip ((ho.proj2.proj1.via v).zip
    ((ho.proj2.proj2.via v).zip hz.proj2))
omit [(i : I) → DecidableEq (T i)] in
theorem pointer (hg : Given m x g) (hf : CanCall m x f)
    (hq : Ready m x q) (hr : Ready m x r) (ht : Ready m x t) (n : ℕ)
    (ha : Ready m x a) (hb : Ready m x b) (hs : Ready m x B) (hc : Ready m x c) :
    Ready m x (fun i =>
      Dispatch.pointer (g i) (f i) (q i) (r i) (t i) n (a i) (b i) (B i) (c i)) := by
  have hl := hg.scripts hg.edges (hg.joint hq hr) ha.singleton n
  have he := hl.keep (fun i v => v.1.2=c i ∧
    admissible (g i) (f i) (t i) (a i) (b i) (B i) v.1)
    (fun u _ hv _ => (hv.proj1.proj2.eq (hc.via u)).and
      ((hg.via u).admitPair (hf.via u) (ht.via u) (ha.via u) (hb.via u) (hs.via u) hv.proj1))
  exact he.serial.headOpt.fromOption
    (((Ready.vac m x V).zip (Ready.fixed _ _ (0:ℚ))).zip (Ready.nil ..))
end Given
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.highest (hm : Ready m x M) (hy : CanCall m x Y) :
    Ready m x (fun i => Net.peak (Y i) (M i)) := by
  have hz := (Ready.fixed m x (0:ℚ)).insert (hm.mapSet Y (fun u a ha => hy u a ha))
  exact hz.peak.change fun _ => dite_eq_left (insert_nonempty ..)
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.radius (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Dispatch.radius C (Y i) (M i)) :=
  (Ready.fixed _ _ C.lamp.radius).mul (hm.highest hy)
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.top (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Bucket.top C (Y i) (M i)) :=
  (Ready.fixed _ _ 4).mul (hm.radius hy C)

theorem Given.primitive (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (C : Dial) (hl : Ready m x L) (hm : Ready m x M)
    (hq : Ready m x q) :
    Ready m x (fun i => Bucket.primitive (g i) (f i) (Y i) C (L i) (M i) (q i)) :=
  hg.items hf hm hq (hl.top hy C) (hm.radius hy C) _ _
omit [(i : I) → DecidableEq (T i)] in
theorem CanCall.allowance (hy : CanCall m x Y) :
    CanCall m x (fun i => allowanceRate (Y i)) :=
  fun ⦃_ _ _⦄ u a ha => (Ready.fixed _ _ R67.prec).mul (hy u a ha)
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem CanCall.device (hu : CanCall m x U) (hy : CanCall m x Y)
    (W : ∀ i,Finset (Spec (V i) (T i))) :
    Circuit m x (fun i => Parcel.device (W i) (U i) (Y i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro J j y r a ha;exact ha.coerce.proj1
  · intro J j y r a ha;exact ha.coerce.proj2.proj1
  · intro J j y r a ha;exact ha.coerce.proj2.proj2.proj1
  intro J j y r a ha
  have h := ha.coerce.proj2.proj2
  exact (h.proj2.subRat (h.proj1.setSum _ (fun v b hb _ => (hu.via r) v b hb))).add
    (h.proj1.setSum _ (fun v b hb _ => (hy.via r) v b hb))
end Tempo.Joint

/-! NextPrice -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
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
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.ticks (hm : Ready m x M) :
    Ready m x (fun i => routeTicks (M i)) :=
  (Ready.fixed m x (0:ℕ)).cons (hm.serial.range.append hm.serial.range)

theorem Ready.routeList {W : ∀ i,Finset (Spec (V i) (T i))}
    (hv : Ready m x (fun i => (univ:Finset (V i)))) (hw : Ready m x W)
    (hu : CanCall m x U) (hy : CanCall m x Y) (C : Dial) (hm : Ready m x M)
    (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => result (Parcel.device (W i) (U i) (allowanceRate (Y i)))
      (window C) (2*(M i).card+1) (a i) (b i)) :=
  ((hu.device hy.allowance W).path hv hw.members (window C) hm.ticks ha hb).change fun i =>
    by rw [tick_count]
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.failing {W : ∀ i, Finset (Spec (V i) (T i))}
    (hw : Ready m x W) (hu : CanCall m x U) :
    Ready m x (fun i => Dispatch.failing (U i) (W i)) :=
  (hw.keep _ (fun s _ hz _ =>
    hz.proj2.proj2.proj2.ratLt (hz.proj2.proj2.proj1.setSum _ fun p v hv _ =>
      (hu.via s) p v hv))).serial.headOpt

theorem Given.nextPrice (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial)
    (hl : Ready m x L) (hm : Ready m x M) (hq : Ready m x q) :
    Ready m x (fun i => nextQuote (g i) (f i) (L i) (M i) (q i) (Y i) (U i) C) := by
  let W := fun i => Bucket.primitive (g i) (f i) (Y i) C (L i) (M i) (q i)
  have hw : Ready m x W := hg.primitive hf hy C hl hm hq
  let Z := fun i => Parcel.device (W i) (U i) (allowanceRate (Y i))
  have hd : Circuit m x Z := hu.device hy.allowance W
  let p := fun i (a b : V i) => (Z i).fee (result (Z i) (window C) (2*(M i).card+1) a b)
  have ht := hg.points.square hg.points p (fun r _ _ ha hb =>
    hd.fee r _ ((hg.points.via r).routeList (hw.via r)
      (hu.via r) (hy.via r) C (hm.via r) ha hb))
  apply ht.change
  intro i
  simp only [nextQuote]
  rw [Desk.square_eq (by simp)]
end Tempo.Joint

/-! HistoryPrice -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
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
    ∃ c : I → Chart,Small (fun i => (m i).size (x i)) (fun i => (c i).bits) ∧
    ∀ i a,a ∈ S i → (c i).accepts (m i) a := by
  choose c he h using (fun i => Chart.common (m i) (word ((S i).serial)))
  exact ⟨c,hs.serial.space.mono he,fun i a ha => h i _ (Chart.unwrap_item
    (a:=a) (mem_serial.mpr ha) List.mem_cons_self)⟩
omit [(i : I) → DecidableEq (T i)] in
omit [(i : I) → DecidableEq (D i)] in
theorem Given.priceChart (hg : Given m x g) (hm : Ready m x M)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial) :
    ∃ d : I → Chart,Small (fun i => (m i).size (x i)) (fun i => (d i).bits) ∧
      ∀ i,Road.Inputs (d i) (m i) (g i) C (Y i) (U i) (M i) := by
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
    Small (fun i => (m i).size (x i)) (fun i => (M i).card) :=
  hm.serial.lengthBound.mono fun _ => (length_serial _).ge
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.subsets (hm : Ready m x M) :
    Capped m x (fun i (A : Finset (T i)) => A ⊆ M i) :=
  ((Capped.items hm).sets hm.setSize).shrink fun _ _ h =>
    ⟨card_le_card h,fun _ e => h e⟩
end Tempo.Joint

/-! Trails -/
namespace Tempo.Joint
open Finset QCode Function
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {x : I → Word} {m : I → Scale} {l : ∀ i,List (B i)}
    {f : ∀ i,A i → A i} {a : ∀ i,A i} {p : ∀ i,A i → Prop} {n : I → ℕ}

theorem Capped.nat (hn : Small (fun i => (m i).size (x i)) n) :
    Capped m x (fun i k => k≤n i) :=
  ⟨_,hn.add (Small.const _ 4),fun _ _ h => (natural_header _ _).trans (Nat.add_le_add_right h _)⟩

theorem Capped.trail (h : Capped m x p) (hl : Ready m x l)
    (ha : Ready m x a) (hc : ∀ i,p i (a i)) (he : ∀ i b,p i b → p i (f i b))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (b : (i:J) → A (j i)),
      Ready (m ∘ j) y b → (∀ i,p (j i) (b i)) → Ready (m ∘ j) y (fun i => f (j i) (b i))) :
    Ready m x (fun i => Tempo.trail (f i) (l i).length (a i)) := by
  have hp := h.pair (h.list hl.lengthBound)
  have ht := hp.iterations (f:=fun i => recordStep (f i)) hl (ha.zip (Ready.nil m x A))
    (by
      intro i t ht
      rw [recordTrail,List.nil_append]
      exact ⟨(trail_closed (hc i) (he i) t).1,(trail_length ..).le.trans ht,
        (trail_closed (hc i) (he i) t).2⟩)
    (fun r b hb u => (body r _ hb.proj1 (fun i => (u i).1)).zip
      (hb.proj2.append (hb.proj1.cons (Ready.nil ..))))
  exact ht.proj2.change (fun i => by rw [recordTrail,List.nil_append])
end Tempo.Joint

/-! Below -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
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

theorem Ready.below (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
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
theorem Ready.lowBand (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Road.lowBand C (Y i) (M i)) := by
  have hh := (hm.mapSet Y (fun u a h => hy u a h)).serial
  have hv := (hh.least (f:=fun _ => id) fun ⦃_ _ _⦄ _ _ h => h).fromOption (Ready.fixed _ _ 0)
  exact hm.keep _ fun u _ ha _ =>
    (hy u _ ha).ratLe ((Ready.fixed _ _ (Bucket.gap C)).mul (hv.via u))

theorem Ready.label (hm : Ready m x M) (hy : CanCall m x Y)
    (C : Dial) (hi : Ready m x i₀) :
    Ready m x (fun i => Dispatch.labels C (Y i) (M i).card (M i) (i₀ i)) := by
  have ht := hm.subsets.trail (f:=fun i => deeper C (Y i)) hm.serial hm
    (fun _ => Subset.rfl) (fun _ _ h => Subset.trans sdiff_subset h)
    (fun r _ hs _ => hs.diff (hs.lowBand (hy.via r) C))
  have hs := (Capped.nat (m:=m) (x:=x) ht.lengthBound).tame
    (f:=fun i => score C (Y i) (i₀ i)) (v:=fun _ => 0)
    (fun i t he => (score_le ..).trans he.length_le)
  refine (ht.induct (Ready.fixed m x 0) hs ?_).change ?_
  · intro J j y u S z hs hz _
    exact hs.inhabited.ite (((hi.via u).setMem (hs.lowBand (hy.via u) C)).ite
      (Ready.fixed ..) (hz.addNat (Ready.fixed ..))) (Ready.fixed ..)
  intro i
  rw [earns,length_serial]
end Tempo.Joint

/-! Keys -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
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
open Road

theorem Ready.remainder {l n : I → ℕ} {k : ℕ} {a : I → Fin k}
    (hl : Ready m x (fun i => List.range (l i))) (hn : Ready m x n)
    (ha : Ready m x a) (he : ∀ i,n i≤l i) : Judge m x (fun i => n i%k=(a i).val) := by
  have hs := ((hl.length.change fun _ => List.length_range).cons hl).toSet
  exact (hs.anyOf (fun i y => n i=(a i).val+k*y)
    (fun ⦃_ _ _⦄ r _ hy _ => (hn.via r).eq ((ha.value.via r).addNat
      ((Ready.fixed _ _ k).mulNat hy)))).iff fun i => Tempo.remainder (a i).isLt (he i)

theorem Ready.keys (hm : Ready m x M) :
    Ready m x (fun i => (univ : Finset (Bucket.key (M i)))) :=
  hm.members.universeProd (Ready.fixed _ _ (univ:Finset (Fin Bucket.shifts)))

theorem Ready.names (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial)
    {k : ∀ i,Bucket.key (M i)} (hk : Ready m x k) :
    Ready m x (fun i => Bucket.names (Y i) (M i)
      (Dispatch.labels C (Y i) (M i).card (M i)) (k i)) := by
  have h := hy.atValue hk.proj1.coerce
  apply hm.keep
  intro J j y r a ha _
  have ht := (hm.via r).label (hy.via r) C ha
  refine ((hy r a ha).ratLe (h.via r)).and
    (Ready.remainder ((hm.serial.range.via r).change (fun _ => congrArg List.range
      (length_serial _))) ht (hk.proj2.via r) ?_).neg
  intro i
  rw [← earns]
  exact (score_le ..).trans (trail_length ..).le
end Tempo.Joint

/-! Quotes -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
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
open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}

theorem Ready.lineup (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Road.lineup C (Y i) (M i).card (M i)) := by
  have ht := hm.subsets.trail (f:=fun i => Dispatch.below C (Y i)) hm.serial hm
    (fun _ => Subset.rfl) (fun _ _ h => (lower_subset ..).trans h)
    (fun r _ hs _ => hs.below (hy.via r) C)
  have hz := ht.filter (fun _ S => S≠∅) (fun _ _ h _ => h.ne (Ready.vac ..))
  have hu := hz.map (fun i => layer C (Y i)) (fun u _ hs _ =>
    (hs.below (hy.via u) C).zip (hs.diff (hs.below (hy.via u) C)))
  exact hu.change fun i => by rw [length_serial]; rfl

theorem Ready.container (hs : Ready m x bs) :
    ∃ X : ∀ i,Finset (T i),Ready m x X ∧ ∀ i,Inside (X i) (bs i) := by
  refine ⟨_,hs.toSet.biUnion (fun _ z => z.1 ∪ z.2)
    (fun _ _ h _ => h.proj1.union h.proj2),?_⟩
  intro i z hz
  have hh : z.1 ∪ z.2 ⊆ (bs i).toFinset.biUnion (fun z => z.1 ∪ z.2) :=
    subset_biUnion_of_mem (fun z : Finset (T i) × Finset (T i) => z.1 ∪ z.2) (List.mem_toFinset.mpr hz)
  exact ⟨Subset.trans subset_union_left hh,Subset.trans subset_union_right hh⟩

theorem Given.quotes (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial) (hs : Ready m x bs) :
    Ready m x (fun i => Road.quotes (g i) (f i) (Y i) (U i) C (bs i)) := by
  obtain ⟨X,hx,he⟩ := hs.container
  obtain ⟨d,hd,h⟩ := hg.priceChart hx hy hu C
  let D := fun i => (d i).grow ((bs i).length*sweepCost C (X i).card)
  have hh : Small (fun i => (m i).size (x i)) (fun i => (D i).bits) :=
    hd.add ((Small.const _ 2).mul (hs.lengthBound.mul
      ((((Small.const _ 2).mul hx.setSize).add (Small.const _ 1)).mul (Small.const _ (units C)))))
  have hp := Capped.table hg.points (Capped.table hg.points (Capped.chart hh))
  have ht := hp.tame (l:=bs) (f:=fun i => rollPrice (g i) (f i) (Y i) (U i) C)
    (v:=fun i => Parcel.direct (g i)) (fun i t e a b =>
      ((h i).running (f i) ((he i).rest e.subset) a b).weaken
        (Nat.mul_le_mul_right _ e.length_le))
  exact hs.induct hg.directTable ht (fun r _ _ ha hb _ => (hg.via r).nextPrice
    (hf.via r) (hy.via r) (hu.via r) C ha.proj1 ha.proj2 hb)

theorem Given.quotePage (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial)
    (hm : Ready m x M) (hk : Ready m x keyOf) :
    Ready m x (fun i => (decks (g i) (f i) (Y i) (U i) C (M i) (keyOf i)).cost) := by
  apply (hg.quotes hf hy hu C ((hm.names hy C hk).lineup hy C)).change
  intro i
  dsimp only [decks]
  rw [Desk.memo_at _ _ (mem_serial.mpr (mem_univ _)),compute_eq,fees_layers]
end Tempo.Joint
