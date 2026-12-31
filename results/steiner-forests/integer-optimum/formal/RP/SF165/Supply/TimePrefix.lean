import RP.SF165.Supply.TimeArcs
import RP.SF165.Supply.TimeClock

/-! The active register stores one choice per redeemed ID. An unredeemed
row has canonical blank state, so no exponential table is encoded. -/
namespace R65.Supply.Sale
noncomputable section
open R67 hiding Net Setup Menu
open Finset
open scoped Classical
variable {V E D T : Type} [DecidableEq E] [DecidableEq T] [DecidableEq D]
    {g : Net V E D} {f : T → Menu D} {S : Finset V}

def record (p : Prefix g f S) := declared p.claims p.tag

theorem record_unique {p q : Prefix g f S}
    (h₁ : p.material=q.material) (h₂ : p.claims=q.claims) (h₃ : record p=record q) : p=q := by
  have htag : p.tag=q.tag := by
    funext i
    by_cases hi : i ∈ p.claims
    · have hmem : (i,p.tag i) ∈ record q := h₃ ▸ mem_image_of_mem _ hi
      obtain ⟨j,_,h⟩ := mem_image.mp hmem
      obtain ⟨rfl,he⟩ := Prod.mk.inj h
      exact he.symm
    exact (p.blank i hi).trans (q.blank _ (h₂ ▸ hi)).symm
  cases p
  cases q
  dsimp at *
  subst_vars
  rfl

instance prefixCode [QCode E] [QCode T] [QCode D]
    (g : Net V E D) (f : T → Menu D) (S : Finset V) : QCode (Prefix g f S) where
  word p := QCode.word (p.material,p.claims,record p)
  sep := by
    intro a b h
    have he := QCode.sep h
    rw [Prod.mk.injEq,Prod.mk.injEq] at he
    exact record_unique he.1 he.2.1 he.2.2

variable [QCode T] [QCode D]
theorem tag_lookup (p : Prefix g f S) (i : T) :
    selectedBy (record p) i=p.tag i := by
  by_cases hi : i ∈ p.claims
  · exact stored _ hi
  have he : (record p).filter (fun t => t.1=i)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hr,hj⟩ := mem_filter.mp hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    exact hi (hj ▸ ht)
  simp [selectedBy,he,p.blank i hi]

end
end R65.Supply.Sale

namespace R65.Supply.Cost
noncomputable section
open Tempo (Scale Word)
open Tempo.Joint
open QCode Finset
open R67 hiding Net Menu Width Pouch center packSize prec Setup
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

open Sale.Dispatch

variable {A A' : ∀ i,Sale.Prefix (g i) (f i) (S i)}
    {W : ∀ i,Finset (T i × Option (D i))}

omit [∀ i,DecidableEq (D i)] [∀ i,Fintype (D i)] in
theorem selectedBy (hw : Ready m x W) (hi : Ready m x i₀) :
    Ready m x (fun i => Sale.selectedBy (W i) (i₀ i)) :=
  ((hw.keep _ fun r _ ht _ => ht.proj1.eq (hi.via r)).serial.headOpt.mapOpt _
    fun _ _ ha _ => ha.proj2).fromOption (Ready.none ..)

omit [∀ i,QCode (V i)] [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)]
     [∀ i,Fintype (D i)] [∀ i,Fintype (E i)] in
theorem witness (hw : Ready m x A) :
    Ready m x (fun i => ((A i).material,(A i).claims,record (A i))) := hw

omit [∀ i,QCode (V i)] [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)]
     [∀ i,Fintype (D i)] [∀ i,Fintype (E i)] in
theorem material (hw : Ready m x A) :
    Ready m x (fun i => (A i).material) := (witness hw).proj1

omit [∀ i,QCode (V i)] [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)]
     [∀ i,Fintype (D i)] [∀ i,Fintype (E i)] in
theorem redeemed (hw : Ready m x A) :
    Ready m x (fun i => (A i).claims) := (witness hw).proj2.proj1

omit [∀ i,QCode (V i)] [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)]
     [∀ i,Fintype (D i)] [∀ i,Fintype (E i)] in
theorem remembered (hw : Ready m x A) :
    CanCall m x (fun i => (A i).tag) :=
  fun ⦃_ _ _⦄ r _ ht =>
    (selectedBy ((witness hw).proj2.proj2.via r) ht).change fun _ => tag_lookup ..

omit [∀ i,QCode (V i)] [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)]
     [∀ i,Fintype (D i)] [∀ i,Fintype (E i)] in
theorem together (ha : Ready m x (fun i => (A i).material))
    (hb : Ready m x (fun i => (A i).claims)) (ht : CanCall m x (fun i => (A i).tag)) :
    Ready m x A :=
  ha.zip (hb.zip (hb.image _ fun r a hu _ => hu.zip (ht r a hu)))

omit [∀ i,QCode (V i)] [∀ i,DecidableEq (V i)] [∀ i,Fintype (V i)]
     [∀ i,Fintype (D i)] [∀ i,Fintype (E i)] in
theorem beginHere (m : I → Scale) (x : I → Word)
    (g : ∀ i,Net (V i) (E i) (D i)) (f : ∀ i,T i → Menu (D i))
    (S : ∀ i,Finset (V i)) :
    Ready m x (fun i => beginAt (g i) (f i) (S i)) :=
  together (Ready.vac ..) (Ready.vac ..) (fun ⦃_ _ _⦄ _ _ _ => Ready.none ..)

theorem ticketBill (hg : Given m x g) (hw : Ready m x A) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Dispatch.bill (A i) (a i) (b i)) :=
  (Ready.fixed m x Cfg.phys).mul (hg.bill (hg.moreEdges (material hw) ha hb))

theorem pay (hg : Given m x g) (hw : Ready m x A) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Dispatch.pay (A i) (a i) (b i)) :=
  together ((material hw).union (hg.moreEdges (material hw) ha hb)) (redeemed (A:=A) hw) (remembered (A:=A) hw)

omit [∀ i,DecidableEq (V i)] in
theorem feeChange (hg : Given m x g) (hf : CanCall m x f) (hu : CanCall m x U) (hw : Ready m x A) :
    Ready m x (fun i => Sale.debit (U i) (A i)) :=
  ((Ready.fixed m x Cfg.phys).mul (hg.bill (material hw))).subRat
    ((redeemed hw).setSum _ fun r _ he _ =>
      actualPrize (hf.via r) (hu.via r) ((remembered hw).via r) he)

omit [∀ i,DecidableEq (V i)] in
theorem diffFee (hg : Given m x g) (hf : CanCall m x f) (hu : CanCall m x U)
    (hw : Ready m x A) (hv : Ready m x A') :
    Ready m x (fun i => Sale.charge (U i) (A i) (A' i)) :=
  (feeChange hg hf hu hv).subRat (feeChange hg hf hu hw)

theorem diffRoots (hg : Given m x g) (hs : Ready m x S) (hw : Ready m x A) (hv : Ready m x A') :
    Ready m x (fun i => Sale.joinsPaid (A i) (A' i)) :=
  (hg.spread (material hw) hs).coe.subRat (hg.spread (material hv) hs).coe

theorem claim (hg : Given m x g) (hf : CanCall m x f) (hs : Ready m x S)
    (hw : Ready m x A) (hb : Ready m x B) {X : ∀ i,Finset (V i)} (hx : Ready m x X) :
    Ready m x (fun i => Dispatch.claim (A i) (B i) (X i)) := by
  have hl : Ready m x (fun i => Dispatch.load (A i) (B i) (X i)) := by
    apply hb.keep
    intro J j y r a ha _
    have h := hg.via r
    have ht := (material hw).via r
    have hu := selected h (hf.via r) (hx.via r) ha
    exact (canReach h ht (packet (hf r a ha) hu)).and
      (h.pin (hs.via r) ht (entry h (hf.via r) ha hu))
  refine together (A:=fun i => Dispatch.claim (A i) (B i) (X i)) (material (A:=A) hw)
    ((redeemed hw).union hl) ?_
  intro J j y r a ha
  exact (ha.setMem ((redeemed hw).via r)).ite (remembered hw r a ha)
    ((ha.setMem (hl.via r)).ite (selected (hg.via r) (hf.via r) (hx.via r) ha) (Ready.none ..))

theorem bonus (hg : Given m x g) (hf : CanCall m x f) (hw : Ready m x A)
    (ha : Ready m x a) (hb : Ready m x B) (hc : Ready m x c) :
    Ready m x (fun i => Sale.bonus (A i) (a i) (B i) (c i)) := by
  have hz : Judge m x (fun i => Sale.Visible (A i) (a i) (B i)) := by
    apply hb.anyOf
    intro J j y r v hv _
    let h := hg.via r
    exact (hv.setMem ((redeemed hw).via r)).and
      (h.walk ((material hw).via r) (ha.via r)
        (entry h (hf.via r) hv (remembered hw r v hv)))
  exact hz.ite hc (Ready.fixed ..)

variable {G : I → Type} [∀ i,QCode (G i)] [∀ i,DecidableEq (G i)]
    {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Parcel.Dispatch.Cut (G i) × V i}

theorem qualifies (hg : Given m x g) (hf : CanCall m x f) (hd : Circuit m x dev)
    (hu : CanCall m x U) (hc : Ready m x c) (hs : Ready m x S)
    (hw : Ready m x A) (ha : Ready m x a) (hl : Ready m x l) (he : Ready m x cut) :
    Judge m x (fun i => Dispatch.qualifies (dev i) (U i) (c i) (A i) (a i) (l i) (cut i)) := by
  have hz := hd.dst.atValue he.proj1.proj2.proj1
  have hr := pay hg (pay hg hw ha he.proj2) he.proj2 hz
  have ht := diffFee hg hf hu hw hr
  have hx := bonus hg hf hr hz (hd.tags he.proj1.proj2.proj2) hc
  have hd' := (hd.fee.atValue he.proj1.proj1).add (hd.value.atValue he.proj1.proj2.proj1)
  have hh := bonus hg hf hw ha (hd.tags hl) hc
  have hj := ((Ready.fixed m x (4:ℚ)).mul hc).mul (diffRoots hg hs hw hr)
  exact (hg.can (material hr) ha hz).and ((hg.can (material hr) ha he.proj2).and
    ((ht.add hx).ratLe ((hd'.add hh).add hj)))

theorem shortcuts (hg : Given m x g) (hf : CanCall m x f) (hd : Circuit m x dev)
    (hu : CanCall m x U) (hc : Ready m x c) (hs : Ready m x S)
    (hw : Ready m x A) (ha : Ready m x a) (hl : Ready m x l) :
    Ready m x (fun i => Dispatch.shortcuts (dev i) (U i) (c i) (A i) (a i) (l i)) :=
  (hl.breaks.pairList hg.points.serial).filter _ fun r _ he _ =>
    qualifies (hg.via r) (hf.via r) (hd.via r) (hu.via r) (hc.via r) (hs.via r)
      (hw.via r) (ha.via r) (hl.via r) he

end
end R65.Supply.Cost
