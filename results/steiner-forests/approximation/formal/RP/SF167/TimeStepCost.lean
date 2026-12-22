import RP.SF167.TimeLane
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

open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}

variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}

namespace Lane
variable (h : Lane m x g f Y U C)
include h

variable (hw : Ready m x A)
include hw

theorem startGate (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => openGate (Y i) (U i) C (A i) (s i) (a i) (b i)) := by
  have ht := h.track hs ha hb
  have he := ((h.drive s).fee.atValue ht).add
    ((Ready.fixed m x (4:ℚ)).mul (hs.proj1.proj2.radius h.rates C))
  exact ((h.graph.ticketBill hw ha hb).ratLe he).ite ((h.graph.pay hw ha hb).zip (Ready.nil ..))
    (hw.zip (hs.resume ha hb ha ht.length).unit)

theorem startOne (hs : Ready m x bs) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.startOne (Y i) (U i) C (A i) (bs i) (a i) (b i)) := by
  apply hs.byList
  · intro J j y r he
    exact ((h.graph.pay hw ha hb).via r).zip (Ready.nil ..) |>.change
      fun i => by rw [he];rfl
  intro J j y r _ _ hz hr he
  exact ((h.via r).startGate (hw.via r) (hz.zip hr) (ha.via r) (hb.via r)).change
    fun i => by rw [he];rfl

theorem attachOne (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.attachOne (Y i) (U i) C (A i) (s i) (a i) (b i)) := by
  have hq := h.graph.joint (h.costs hs.proj2) (hs.proj1.proj1.top h.rates C)
  have he := hq.cell h.graph.points h.graph.points ha hb
  exact ((h.graph.ticketBill hw ha hb).ratLe he).ite ((h.graph.pay hw ha hb).zip (Ready.nil ..))
    (hw.zip (hs.proj2.send ha hb).unit)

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
  have ht := h.graph.shortcuts h.pouch hd h.prizes (hs.proj1.proj2.radius h.rates C)
    hS hw hv (hj.cons hl)
  apply ht.headOpt.byOption
  · intro J k y r he
    have hr := hs.resume ha hb (hd.dst.atValue hj) hl.length
    have hw' := hw.zip ((h.unpack hs hj.coerce).append hr.unit)
    exact (hw'.via r).change fun i => by dsimp only [Road.onItem];rw [he]
  intro J k y r z hz he
  have hz' := hd.dst r _ hz.proj1.proj2.proj1
  have hg := h.graph.via r
  have hq := hg.pay (hg.pay (hw.via r) (hv.via r) hz.proj2) hz.proj2 hz'
  have hu' := (hs.via r).resume (ha.via r) (hb.via r) hz' hz.proj1.proj2.proj2.length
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
end Lane
end Tempo
