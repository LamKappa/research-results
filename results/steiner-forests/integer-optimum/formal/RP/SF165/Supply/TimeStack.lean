import RP.SF165.Supply.TimePrefix
import RP.SF165.Supply.TimePages

/-! A single interpreter step is timed on the actual ordered task,
including the remembered endpoint set of the current choice. -/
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
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem send (hs : Ready m x bs) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.send (bs i) (a i) (b i)) :=
  (hs.zip (ha.zip hb)).left _
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem resume (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b)
    (hu : Ready m x u) (hn : Ready m x num) :
    Ready m x (fun i => Road.resume (s i) (a i) (b i) (u i) (num i)) :=
  (((hs.zip (ha.zip (hb.zip (hu.zip hn)))).left _).right _).right _
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem link (hs : Ready m x s) (hv : Ready m x v) :
    Ready m x (fun i => Road.link (s i) (v i)) :=
  ((hs.zip hv).left _).right _

omit [∀ i,DecidableEq (T i)] [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)] in
theorem markTask (hm : Ready m x M) (hv : Ready m x S) :
    Ready m x (fun i => Road.mark (V i) (M i) (S i)) :=
  (((hm.zip hv).right _).right _).right _
structure Controller (m : I → Scale) (x : I → Word) (g : ∀ i,Net (V i) (E i) (D i))
    (f : ∀ i,T i → Menu (D i)) (Y U : ∀ i,T i → ℚ) (_C : Dial) : Prop where
  graph : Given m x g
  pouch : CanCall m x f
  rates : CanCall m x Y
  prizes : CanCall m x U
namespace Controller
variable (h : Controller m x g f Y U C)
include h
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem via (r : Refines m x y j) :
    Controller (m ∘ j) y (fun i => g (j i)) (fun i => f (j i)) (fun i => Y (j i)) (fun i => U (j i)) C :=
  ⟨h.graph.via r,h.pouch.via r,h.rates.via r,h.prizes.via r⟩

theorem costs (hs : Ready m x bs) :
    Ready m x (fun i => Road.quotes (g i) (f i) (Y i) (U i) C (bs i)) :=
  quotes h.graph h.pouch h.rates h.prizes C hs

theorem strip (hs : Ready m x s) :
    Ready m x (fun i => Road.strip (g i) (f i) (Y i) (U i) C (s i)) :=
  primitive h.graph h.pouch h.rates C hs.proj1.proj1 hs.proj1.proj2 (h.costs hs.proj2)
omit [(i : I) → DecidableEq (D i)] in
theorem drive (s : ∀ i,Road.Stamp (T i)) :
    Circuit m x (fun i => Road.drive (g i) (f i) (Y i) (U i) C (s i)) :=
  h.prizes.device (allowance h.rates) _

theorem track (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.track (g i) (f i) (Y i) (U i) C (s i) (a i) (b i)) :=
  routeList h.graph.points (h.strip hs) h.prizes h.rates C hs.proj1.proj2 ha hb

theorem legs (hs : Ready m x s) (hi : Ready m x item) :
    Ready m x (fun i => Road.legs (g i) (f i) (Y i) (U i) C (s i) (item i)) :=
  (pointer h.graph h.pouch (h.costs hs.proj2) (top hs.proj1.proj1 h.rates C)
    (radius hs.proj1.proj2 h.rates C) (lengthBound C)
      hi.proj1 hi.proj2.proj1 hi.proj2.proj2.proj1 hi.proj2.proj2.proj2).proj2

theorem promises (hs : Ready m x s) (hi : Ready m x item) :
    Ready m x (fun i => Road.promises (g i) (f i) (Y i) (U i) C (s i) (item i)) :=
  (pointer h.graph h.pouch (h.costs hs.proj2) (top hs.proj1.proj1 h.rates C)
    (radius hs.proj1.proj2 h.rates C) (lengthBound C)
      hi.proj1 hi.proj2.proj1 hi.proj2.proj2.proj1 hi.proj2.proj2.proj2).proj1.proj1

theorem unpack (hs : Ready m x s) (hi : Ready m x item) :
    Ready m x (fun i => Road.unpack (g i) (f i) (Y i) (U i) C (s i) (item i)) :=
  ((h.legs hs hi).map _ fun r _ hv _ => link (hs.via r) hv).append
    (markTask hi.proj2.proj2.proj1 (h.promises hs hi)).unit
end Controller
namespace Controller
variable (h : Controller m x g f Y U C)
include h
variable (hw : Ready m x A)
include hw

theorem startGate (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => openGate (Y i) (U i) C (A i) (s i) (a i) (b i)) := by
  have ht := h.track hs ha hb
  have he := ((h.drive s).fee.atValue ht).add
    ((Ready.fixed m x (4:ℚ)).mul (radius hs.proj1.proj2 h.rates C))
  exact ((ticketBill h.graph hw ha hb).ratLe he).ite ((pay h.graph hw ha hb).zip (Ready.nil ..))
    (hw.zip (resume hs ha hb ha ht.length).unit)

theorem startOne (hs : Ready m x bs) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.startOne (Y i) (U i) C (A i) (bs i) (a i) (b i)) := by
  apply hs.byList
  · intro J j y r he
    exact ((pay h.graph hw ha hb).via r).zip (Ready.nil ..) |>.change
      fun i => by rw [he];rfl
  intro J j y r _ _ hz hr he
  exact ((h.via r).startGate (hw.via r) (hz.zip hr) (ha.via r) (hb.via r)).change
    fun i => by rw [he];rfl

theorem attachOne (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.attachOne (Y i) (U i) C (A i) (s i) (a i) (b i)) := by
  have hq := joint h.graph (h.costs hs.proj2) (top hs.proj1.proj1 h.rates C)
  have he := hq.cell h.graph.points h.graph.points ha hb
  exact ((ticketBill h.graph hw ha hb).ratLe he).ite ((pay h.graph hw ha hb).zip (Ready.nil ..))
    (hw.zip (send hs.proj2 ha hb).unit)
variable (hS : Ready m x S)
include hS
set_option maxHeartbeats 1200000 in
theorem onItem (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b)
    (hv : Ready m x u) {j : ∀ i,↥(Road.strip (g i) (f i) (Y i) (U i) C (s i))}
    {l : ∀ i,List ↥(Road.strip (g i) (f i) (Y i) (U i) C (s i))}
    (hj : Ready m x j) (hl : Ready m x l) :
    Ready m x (fun i => Road.onItem (Y i) (U i) C (A i) (s i) (a i) (b i)
      (u i) (j i) (l i)) := by
  have hd := h.drive s
  have ht := shortcuts h.graph h.pouch hd h.prizes (radius hs.proj1.proj2 h.rates C)
    hS hw hv (hj.cons hl)
  apply ht.headOpt.byOption
  · intro J k y r he
    have hr := resume hs ha hb (hd.dst.atValue hj) hl.length
    have hw' := hw.zip ((h.unpack hs hj.coerce).append hr.unit)
    exact (hw'.via r).change fun i => by dsimp only [Road.onItem];rw [he]
  intro J k y r z hz he
  have hz' := hd.dst r _ hz.proj1.proj2.proj1
  have hg := h.graph.via r
  have hq := pay hg (pay hg (hw.via r) (hv.via r) hz.proj2) hz.proj2 hz'
  have hu' := resume (hs.via r) (ha.via r) (hb.via r) hz' hz.proj1.proj2.proj2.length
  exact (hq.zip hu'.unit).change fun i => by dsimp only [Road.onItem];rw [he];rfl

theorem follow (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b)
    (hv : Ready m x u) {l : ∀ i,List ↥(Road.strip (g i) (f i) (Y i) (U i) C (s i))}
    (hl : Ready m x l) :
    Ready m x (fun i => followOne (Y i) (U i) C (A i) (s i) (a i) (b i) (u i) (l i)) := by
  apply hl.byList
  · exact fun r he => ((hw.via r).zip (Ready.nil ..)).change fun i => by rw [he];rfl
  intro J j y r a l hi hl he
  exact ((h.via r).onItem (hw.via r) (hS.via r) (hs.via r)
    (ha.via r) (hb.via r) (hv.via r) hi hl).change fun i => by rw [he];rfl

theorem returnTo (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b)
    (hv : Ready m x u) (hn : Ready m x num) :
    Ready m x (fun i => Road.returnTo (Y i) (U i) C (A i) (s i) (a i) (b i) (u i) (num i)) :=
  let l := h.track hs ha hb
  h.follow hw hS hs ha hb hv (l.drop (l.length.subNat hn))
end Controller
namespace Controller
variable (h : Controller m x g f Y U C)
include h

theorem push (hs : Ready m x S) (hw : Ready m x A) (hi : Ready m x job) :
    Ready m x (fun i => Road.push (Y i) (U i) C (A i) (job i)) := by
  apply hi.bySum
  · intro J j y r z hz he
    exact ((h.via r).startOne (hw.via r) hz.proj1 hz.proj2.proj1 hz.proj2.proj2).change
      fun i => by rw [he];rfl
  intro J j y r z hz he
  apply hz.bySum
  · intro K k w t b hb eq
    exact ((h.via (r.comp t)).attachOne (hw.via (r.comp t)) hb.proj1 hb.proj2.proj1
      hb.proj2.proj2).change fun i => by rw [he,eq];rfl
  intro K k w t b hb eq
  apply hb.bySum
  · intro L l a v o ho hv
    have p := (r.comp t).comp v
    exact ((h.via p).returnTo (hw.via p) (hs.via p) ho.proj1 ho.proj2.proj1
      ho.proj2.proj2.proj1 ho.proj2.proj2.proj2.proj1 ho.proj2.proj2.proj2.proj2).change
        fun i => by rw [he,eq,hv];rfl
  intro L l a v o ho hv
  have p := (r.comp t).comp v
  have hm := claim (h.graph.via p) (h.pouch.via p) (hs.via p) (hw.via p) ho.proj1 ho.proj2
  exact (hm.zip (Ready.nil ..)).change fun i => by rw [he,eq,hv];rfl

theorem tick (hs : Ready m x S) (hz : Ready m x z) :
    Ready m x (fun i => Road.next (Y i) (U i) C (z i)) := by
  apply hz.proj2.byList
  · exact fun r he => (hz.via r).change fun i => by rw [Road.next,he]
  intro J j y r v l hv hl he
  have hu := (h.via r).push (hs.via r) (hz.proj1.via r) hv
  exact (hu.proj1.zip (hu.proj2.append hl)).change fun i => by rw [Road.next,he];rfl
end Controller
end
end R65.Supply.Cost