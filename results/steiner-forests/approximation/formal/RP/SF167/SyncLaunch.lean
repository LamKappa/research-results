import RP.SF167.TimeDeliver
import RP.SF167.SyncTicket

/-! Lane -/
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
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.send (hs : Ready m x bs) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.send (bs i) (a i) (b i)) :=
  (hs.zip (ha.zip hb)).left _
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.resume (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b)
    (hu : Ready m x u) (hn : Ready m x num) :
    Ready m x (fun i => Road.resume (s i) (a i) (b i) (u i) (num i)) :=
  (((hs.zip (ha.zip (hb.zip (hu.zip hn)))).left _).right _).right _
omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.link (hs : Ready m x s) (hv : Ready m x v) :
    Ready m x (fun i => Road.link (s i) (v i)) :=
  ((hs.zip hv).left _).right _
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.mark (V : I → Type) [∀ i,QCode (V i)] (hm : Ready m x M) :
    Ready m x (fun i => Road.mark (V i) (M i)) :=
  ((hm.right _).right _).right _
structure Lane (m : I → Scale) (x : I → Word) (g : ∀ i,Net (V i) (E i) (D i))
    (f : ∀ i,T i → Pouch (D i)) (Y U : ∀ i,T i → ℚ) (_C : Dial) : Prop where
  graph : Given m x g
  pouch : CanCall m x f
  rates : CanCall m x Y
  prizes : CanCall m x U
namespace Lane
variable (h : Lane m x g f Y U C)
include h
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem via (r : Refines m x y j) :
    Lane (m ∘ j) y (fun i => g (j i)) (fun i => f (j i)) (fun i => Y (j i)) (fun i => U (j i)) C :=
  ⟨h.graph.via r,h.pouch.via r,h.rates.via r,h.prizes.via r⟩

theorem costs (hs : Ready m x bs) :
    Ready m x (fun i => Road.quotes (g i) (f i) (Y i) (U i) C (bs i)) :=
  h.graph.quotes h.pouch h.rates h.prizes C hs

theorem strip (hs : Ready m x s) :
    Ready m x (fun i => Road.strip (g i) (f i) (Y i) (U i) C (s i)) :=
  h.graph.primitive h.pouch h.rates C hs.proj1.proj1 hs.proj1.proj2 (h.costs hs.proj2)
omit [(i : I) → DecidableEq (D i)] in
theorem drive (s : ∀ i,Road.Stamp (T i)) :
    Circuit m x (fun i => Road.drive (g i) (f i) (Y i) (U i) C (s i)) :=
  h.prizes.device h.rates.allowance _

theorem track (hs : Ready m x s) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Road.track (g i) (f i) (Y i) (U i) C (s i) (a i) (b i)) :=
  h.graph.points.routeList (h.strip hs) h.prizes h.rates C hs.proj1.proj2 ha hb

theorem legs (hs : Ready m x s) (hi : Ready m x item) :
    Ready m x (fun i => Road.legs (g i) (f i) (Y i) (U i) C (s i) (item i)) :=
  (h.graph.pointer h.pouch (h.costs hs.proj2) (hs.proj1.proj1.top h.rates C)
    (hs.proj1.proj2.radius h.rates C) (lengthBound C)
      hi.proj1 hi.proj2.proj1 hi.proj2.proj2.proj1 hi.proj2.proj2.proj2).proj2

theorem unpack (hs : Ready m x s) (hi : Ready m x item) :
    Ready m x (fun i => Road.unpack (g i) (f i) (Y i) (U i) C (s i) (item i)) :=
  ((h.legs hs hi).map _ fun r _ hv _ => (hs.via r).link hv).append
    (hi.proj2.proj2.proj1.mark V).unit
end Lane
end Tempo.Joint

/-! StepCost -/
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
end Tempo.Joint

/-! Advance -/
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
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}
namespace Lane
variable (h : Lane m x g f Y U C)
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
  have hm := (h.graph.via p).claim (h.pouch.via p) (hs.via p) (hw.via p) ho
  exact (hm.zip (Ready.nil ..)).change fun i => by rw [he,eq,hv];rfl

theorem tick (hs : Ready m x S) (hz : Ready m x z) :
    Ready m x (fun i => Road.next (Y i) (U i) C (z i)) := by
  apply hz.proj2.byList
  · exact fun r he => (hz.via r).change fun i => by rw [Road.next,he]
  intro J j y r v l hv hl he
  have hu := (h.via r).push (hs.via r) (hz.proj1.via r) hv
  exact (hu.proj1.zip (hu.proj2.append hl)).change fun i => by rw [Road.next,he];rfl
end Lane
end Tempo.Joint

/-! Meter -/
namespace Tempo.Joint
open Finset QCode
def Meter {I : Type} (m : I → Scale) (x : I → Word) (n : I → ℕ) :=
  Ready m x (fun i => List.range (n i))
variable {I J : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I} {n k : I → ℕ}
    {l : ∀ i,List (A i)} {S : ∀ i,Finset (A i)}

theorem Ready.count (h : Ready m x l) : Meter m x (fun i => (l i).length) := h.range

theorem Ready.amount (h : Ready m x S) : Meter m x (fun i => (S i).card) :=
  h.serial.range.change fun _ => congrArg List.range (length_serial _)
namespace Meter

theorem list (h : Meter m x n) : Ready m x (fun i => List.range (n i)) := h

theorem via (h : Meter m x n) (r : Refines m x y j) : Meter (m ∘ j) y (fun i => n (j i)) :=
  h.list.via r

theorem fixed (m : I → Scale) (x : I → Word) (n : ℕ) : Meter m x (fun _ => n) := Ready.fixed _ _ _

theorem ready (h : Meter m x n) : Ready m x n :=
  h.list.length.change fun _ => List.length_range

theorem small (h : Meter m x n) : Small (fun i => (m i).size (x i)) n :=
  h.list.lengthBound.mono fun _ => List.length_range.ge

theorem add (h : Meter m x n) (e : Meter m x k) : Meter m x (fun i => n i+k i) :=
  (h.list.append e.list).range.change fun _ => by rw [List.length_append,List.length_range,
    List.length_range]

theorem mul (h : Meter m x n) (e : Meter m x k) : Meter m x (fun i => n i*k i) :=
  (h.list.pairList e.list).range.change fun _ => by rw [List.length_product,List.length_range,
    List.length_range]

theorem pow (h : Meter m x n) (d : ℕ) : Meter m x (fun i => (n i)^d) := by
  induction d with
  | zero => simpa only [pow_zero] using fixed m x 1
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem change (h : Meter m x n) (he : ∀ i,n i=k i) : Meter m x k :=
  h.list.change fun i => congrArg List.range (he i)

theorem smaller (h : Meter m x n) (hk : Ready m x k) (he : ∀ i,k i≤n i) : Meter m x k :=
  (h.list.drop (h.ready.subNat hk)).range.change fun i => by
    rw [List.length_drop,List.length_range,Nat.sub_sub_self (he i)]
end Meter

theorem Capped.cycle {p : ∀ i,A i → Prop} {f : ∀ i,A i → A i} {a : ∀ i,A i}
    (hp : Capped m x p) (hn : Meter m x n)
    (ha : Ready m x a) (he : ∀ i k,k ≤ n i → p i ((f i)^[k] (a i)))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ (b : ∀ t,A (j t)),Ready (m ∘ j) y b → (∀ t,p (j t) (b t)) →
      Ready (m ∘ j) y (fun t => f (j t) (b t))) :
    Ready m x (fun i => (f i)^[n i] (a i)) :=
  (hp.iterations (f:=f) hn.list ha (fun i k h => he i k (h.trans List.length_range.le)) body).change
    fun _ => by rw [List.length_range]
end Tempo.Joint

/-! MeterStep -/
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
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem Given.smallJob (hg : Given m x g) (hm : Ready m x M) :
    Capped m x (fun i (t : Job (V i) (T i)) => Road.fits (M i) t) := by
  have hv := Capped.uni hg.points
  have hh := hm.subsets
  have hu := hh.pair hh
  have hb := hu.list hm.setSize
  have ht := hu.pair hb
  have hn := Capped.nat (x:=x) (m:=m) (((Small.const _ 2).mul hm.setSize).add (Small.const _ 1))
  have hp := hv.pair hv
  have hc := hv.pair (hv.pair (hv.pair hn))
  apply ((hb.pair hp).sum ((ht.pair hp).sum ((ht.pair hc).sum hh))).shrink
  intro i j h
  rcases j with ⟨r,x,y⟩|⟨s,x,y⟩|⟨s,x,y,v,n⟩|L
  · exact ⟨h,trivial,trivial⟩
  · exact ⟨h,trivial,trivial⟩
  · change good (M i) s ∧ _ at h
    exact ⟨h.1,trivial,trivial,trivial,h.2⟩
  exact h
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem Given.smallRecord (hg : Given m x g) (hm : Ready m x M)
    (f : ∀ i,T i → Pouch (D i)) (S : ∀ i,Finset (V i)) :
    Capped m x (fun i (p : Parcel.Prefix (g i) (f i) (S i)) => p.claims ⊆ M i) :=
  ((Capped.field hg.edges).pair hm.subsets).ofCode
    (f:=fun _ p => (p.material,p.claims)) (fun _ _ => rfl) (fun _ _ h => ⟨trivial,h⟩)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem Given.smallFrame (hg : Given m x g) (hm : Ready m x M)
    (f : ∀ i,T i → Pouch (D i)) (S : ∀ i,Finset (V i))
    (hn : Small (fun i => (m i).size (x i)) num) :
    Capped m x (fun i (p : Frame (g i) (f i) (S i)) => Road.stable (M i) (num i) p) :=
  (hg.smallRecord hm f S).pair ((hg.smallJob hm).list hn)

theorem Meter.rate (hn : Meter m x num) (C : Dial) :
    Meter m x (fun i => Road.clock C (num i)) :=
  (((((Meter.fixed m x 2).mul hn).add (Meter.fixed _ _ 1)).mul
    (Meter.fixed _ _ (lengthBound C+2))).add (Meter.fixed _ _ 1)).add (Meter.fixed _ _ 1)

theorem Lane.walk (h : Lane m x g f Y U C)
    (hs : Ready m x S) (hm : Ready m x M)
    (hw : Ready m x A) (hb : Ready m x bag)
    (hz : ∀ i,(A i).claims ⊆ M i) (he : ∀ i,∀ a ∈ bag i,fits (M i) a)
    (hn : Meter m x num) :
    Ready m x (fun i => (Road.next (Y i) (U i) C)^[num i] (A i,bag i)) := by
  have hl := hb.lengthBound.add (hn.small.mul (Small.const _ (stepSize C)))
  apply (h.graph.smallFrame hm f S hl).cycle hn (hw.zip hb)
  · intro i t ht
    have hh : stable (M i) (bag i).length (A i,bag i) := ⟨hz i,le_rfl,he i⟩
    exact (hh.steps (Y i) (U i) C t).pad (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
  exact fun r _ p _ => (h.via r).tick (hs.via r) p

theorem Lane.resolve (h : Lane m x g f Y U C)
    (hs : Ready m x S) (hm : Ready m x M)
    (hw : Ready m x A) (hb : Ready m x bag)
    (hz : ∀ i,(A i).claims ⊆ M i) (he : ∀ i,∀ a ∈ bag i,fits (M i) a)
    (hn : Meter m x num) (hr : ∀ i,Road.Runs (Y i) (U i) C (A i) (bag i) (A' i) (num i)) :
    Ready m x A' :=
  (h.walk hs hm hw hb hz he hn).proj1.change fun i => by rw [(hr i).finish le_rfl]
end Tempo.Joint

/-! OutputClock -/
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
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.overhead (hm : Ready m x M) (C : Dial) :
    Meter m x (fun i => Dispatch.overhead C (M i)) :=
  (Meter.fixed _ _ (Bucket.lengthBound C)).mul ((Meter.fixed _ _ 3).mul hm.amount)
omit [(i : I) → DecidableEq (T i)] in
theorem Ready.issue (hm : Ready m x M) (C : Dial) :
    Meter m x (fun i => Road.issue C (M i)) :=
  let o := hm.overhead C
  let b := (Meter.fixed _ _ (Bucket.lengthBound C)).add (o.mul ((Meter.fixed _ _ 1).add hm.amount))
  ((b.mul (hm.amount.rate C)).add (Meter.fixed _ _ (Bucket.lengthBound C))).add (Meter.fixed _ _ 1)
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
omit [(i : I) → DecidableEq (T i)] in
theorem Given.permit (hg : Given m x g) (hm : Ready m x M) (C : Dial) :
    Meter m x (fun i => Road.permit (V i) C (M i)) :=
  let o := hm.overhead C
  ((Meter.fixed _ _ 1).add o).add (o.mul (hg.points.amount.add hm.amount))
omit [(i : I) → QCode (V i)] [(i : I) → QCode (D i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.repin (hw : Ready m x A) (a : ∀ i,V i) :
    Ready m x (fun i => (A i).introduce (a i)) := hw
namespace Lane
variable (h : Lane m x g f Y U C) (hm : Ready m x M)
include h hm
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem lineup (hk : Ready m x keyOf) :
    Ready m x (fun i => listed C (Y i) (M i) (keyOf i)) :=
  (hm.names h.rates C hk).lineup h.rates C
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem chosen (ho : Ready m x opt) :
    Ready m x (fun i => Road.chosen C (Y i) (M i) (opt i)) :=
  (ho.mapOpt _ (fun r _ hk _ => (h.via r).lineup (hm.via r) hk)).fromOption (Ready.nil ..)

theorem runOnce (hs : Ready m x S) (hw : Ready m x A) (hz : ∀ i,(A i).claims ⊆ M i)
    (hbs : Ready m x bs) (hc : ∀ i,bounded (M i) (bs i))
    (ha : Ready m x a) (hb : Ready m x b) (hn : Meter m x num)
    (he : ∀ i,(mainJob (Y i) (U i) C (bs i) (a i) (b i) (A i)).ticks ≤ num i) :
    Ready m x (fun i => (mainJob (Y i) (U i) C (bs i) (a i) (b i) (A i)).out) := by
  refine h.resolve hs hm hw (hbs.send ha hb).unit hz ?_ (hn.mul (hm.amount.rate C)) ?_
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
  have ht := h.graph.favorite h.pouch h.rates h.prizes C hm hv
  have hr := h.chosen hm ht
  have he (i) := (admits (hy i) (hc i) (A i) (hz i) (v:=v i) (hj i)).2
  have hd (i) : depart (sendBy (g i) (f i) (Y i) (U i) C (M i)) (v i) (A i) =
      mainJob (Y i) (U i) C (Road.chosen C (Y i) (M i)
        (preferred (g i) (f i) (Y i) (U i) C (M i) (v i))) (v i).1 (v i).2
        ((A i).introduce (v i).1) := by rw [depart,sendBy,chosen_fn];rfl
  exact (h.runOnce hm (hv.proj1.insert hs) (hw.repin _) hz hr (fun _ => chosen_ok ..)
    hv.proj1 hv.proj2 (h.graph.permit hm C) (fun i => by rw [← hd];exact he i)).change
      fun i => by rw [hd]
end Lane
end Tempo.Joint

/-! FirstCargo -/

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
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}
namespace Lane
variable (h : Lane m x g f Y U C)
include h

theorem alertId (hm : Ready m x M) :
    Ready m x (fun i => alertIndex (g i) (f i) (Y i) (U i) C (M i)) :=
  h.graph.firstAlert h.pouch h.rates h.prizes C hm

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
    h.resolve hw.proj2.proj1.singleton hm (Ready.beginHere m x g f H)
      (h.unpack hw.proj1 hw.proj2) (fun _ => empty_subset _) (fun i => (ht i).1)
        (hm.issue C) (fun i => (ht i).2)
  exact hr.witness.change fun i => by rw [ticket_eq];rfl

theorem first (hm : Ready m x M) (hk : Ready m x keyOf)
    (hy : ∀ i,∀ t ∈ M i,0 < Y i t) :
    Ready m x (fun i =>
      (decks (g i) (f i) (Y i) (U i) C (M i) (keyOf i)).first.map Road.delivery) := by
  have ht := h.graph.mark h.pouch h.rates h.prizes C (h.lineup hm hk)
  have hu := ht.mapOpt (fun i t => delivery (ticket (g i) (f i) (Y i) (U i) C t))
    (fun r _ hw he => (h.via r).earlyTicket (hm.via r) hw
      (fun _ => listed_ok ..) he (fun i => early (hy _) (he i)))
  exact hu.change fun _ => by rw [listed_layers,marker_maps,Option.map_map];rfl
end Lane
end Tempo.Joint

/-! Deliver -/
namespace Tempo.Joint
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : I → Scale} {x : I → Word} {p : I → Prop} {a : ∀ i,A i}

theorem Judge.branch (h : Judge m x p)
    (yes : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      (∀ i,p (j i)) → Ready (m ∘ j) y (fun i => a (j i)))
    (no : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      (∀ i,¬p (j i)) → Ready (m ∘ j) y (fun i => a (j i))) :
    Ready m x a :=
  h.cases (yes (j:=Subtype.val) (Fast.self ..) fun i => i.property)
    (no (j:=Subtype.val) (Fast.self ..) fun i => i.property)

theorem Ready.negate {c : I → ℚ} (hc : Ready m x c) :
    Ready m x (fun i => -c i) :=
  ((Ready.fixed _ _ (0:ℚ)).subRat hc).change fun _ => zero_sub _
end Tempo.Joint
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
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}
variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}
variable {w₀ : ∀ i,Train (g i) (f i)}
omit [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.wagon (h : Ready m x w₀) :
    Ready m x (fun i => (w₀ i).data) := h
omit [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.stock (h : Ready m x w₀) :
    Ready m x (fun i => (w₀ i).stock) := h.wagon.proj2.proj2
omit [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.train (hz : Ready m x Z) (hs : Ready m x S) (hw : Ready m x A) :
    Ready m x (fun i => (⟨Z i,S i,A i⟩:Train (g i) (f i))) :=
  hz.zip (hs.zip hw)
omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem Given.fleet (hg : Given m x g) (f : ∀ i,T i → Pouch (D i)) (hm : Ready m x M) :
    Capped m x (fun i (w : Train (g i) (f i)) => Train.Sound (M i) w) :=
  ((Capped.field (hg.points.universeProd hg.points)).pair ((Capped.field hg.points).pair
    ((Capped.field hg.edges).pair hm.subsets))).ofCode (f:=fun _ => Train.data)
      (fun _ _ => rfl) (fun _ _ h => ⟨trivial,trivial,trivial,h.2⟩)
namespace Lane
variable (h : Lane m x g f Y U C) (hm : Ready m x M)
include h hm

theorem highest (hz : Ready m x Z) (he : ∀ i,(Z i).Nonempty) :
    Ready m x (fun i => Dispatch.highest
      (Dispatch.weight (g i) (f i) (Y i) (U i) C (M i)) (Z i) (he i)) := by
  have hv := h.graph.weight h.pouch h.rates h.prizes C hm
  apply hz.serial.cheapest _ (hz.serial.head fun i => by simp [(he i).ne_empty])
  exact fun ⦃_ _ _⦄ r v ht => (hv r v ht).negate

theorem turn (hy : ∀ i,∀ t ∈ M i,0 < Y i t)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C (M i))
    (hw : Ready m x w₀) (hh : ∀ i,Train.Sound (M i) (w₀ i)) :
    Ready m x (fun i => Train.turn (Y i) (U i) C (M i) (w₀ i)) := by
  have hl : Ready m x (fun i => (w₀ i).left) := hw.wagon.proj1
  have hr : Ready m x (fun i => (w₀ i).roots) := hw.wagon.proj2.proj1
  apply hl.inhabited.branch
  · intro J j y r he
    have h₁ := h.via r
    have ht := hw.via r
    have ha := hl.via r
    have hb := hr.via r
    have hv := h₁.highest (hm.via r) ha he
    have hd := h₁.departure (hm.via r) hb ht.stock (fun i => (hh _).2) hv
      (fun i => (hh (j i)).1 _ (highest_ok _ _ (he i)).1)
      (fun _ => hy _) (fun _ => hc _)
    exact ((ha.erase hv).train (hv.proj1.insert hb) hd).change
      fun i => by rw [Train.turn,dite_eq_left (he i)]
  exact fun r he => (hw.via r).change fun i => by rw [Train.turn,dite_eq_right (he i)]

theorem delivery (hy : ∀ i,∀ t ∈ M i,0 < Y i t)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C (M i))
    (hz : Ready m x Z) (hj : ∀ i,Supplied (g i) univ (Z i)) :
    Ready m x (fun i => Road.delivery (Dispatch.loads (g i) (f i) (Y i) (U i) C (M i) (Z i))) := by
  have hw : Ready m x (fun i => Train.zero (g i) (f i) (Z i)) :=
    hz.train (Ready.vac m x V) (Ready.beginHere _ _ _ _ _)
  have hu := (h.graph.fleet f hm).cycle (f:=fun i => Train.turn (Y i) (U i) C (M i))
    hz.amount hw (fun i k _ => Train.turns (hy i) (hc i) ⟨hj i,empty_subset _⟩ k)
    (fun r _ he hh => (h.via r).turn (hm.via r) (fun _ => hy _) (fun _ => hc _) he hh)
  exact hu.stock.witness.change fun _ => Train.loaded ..
end Lane
end Tempo.Joint
