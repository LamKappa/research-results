import RP.Tempo.Aggregate
import RP.Ticket.Tape
namespace Tempo
open Finset QCode Tickets

variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
  {m : Scale} {x : I → Word} {l : ∀ i,List (A i)}

theorem Tame.selection [∀ i,DecidableEq (A i)] (h : Ready m x l)
    (f : (i:I) → A i → Finset (A i) → Finset (A i))
    (hs : ∀ i (t : List (A i)),(t.foldr (f i) ∅).serial ⊆ t) :
    Tame m x (fun _ => ∅) l f := by
  have ht := h.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul h.space))
  apply Small.mono (ht.pull (Tail.i (l:=l)))
  intro t
  let u := t.t.foldr (f t.i) ∅
  have hsub : u ⊆ t.t.toFinset := fun a ha =>
    List.mem_toFinset.mpr (hs t.i t.t (mem_serial.mpr ha))
  have he : u.serial.length ≤ (l t.i).length := by
    rw [length_serial]
    exact ((card_le_card hsub).trans t.t.toFinset_card_le).trans t.sub.length_le
  exact (room.total m (l:=u.serial) (x:=room m (l t.i)) (fun _ ha =>
    room.member m (t.sub.subset (hs t.i t.t ha)))).trans (Nat.mul_le_mul_right _ he)

variable [∀ i,DecidableEq (A i)] {F : ∀ i,Fam (A i)} {C : ∀ i, Finset (A i)}

namespace Ready
theorem hull (hf : Ready m x F) : Ready m x (fun i => Tickets.hull (F i)) :=
  hf.biUnion (fun _ => id) (fun _ _ ha _ => ha)

def accept {α : Type} [DecidableEq α] (X : Finset α) (T : Fam α) :=
  if Disjoint X (Tickets.hull T) then Insert.insert X T else T

theorem pack_fold {α : Type} [DecidableEq α] (X : List (Finset α)) :
    X.foldr accept ∅ = pack X := by
  induction X <;> simp_all [pack,accept]

theorem pack {L : ∀ i,List (Finset (A i))} (h : Ready m x L) :
    Ready m x (fun i => Tickets.pack (L i)) := by
  have hb := Tame.selection h (fun _ => accept) (by
    intro i t a ha;rw [pack_fold,mem_serial] at ha;exact in_pack ha)
  exact (h.induct (vac _ _ _) hb fun _ _ _ ha hb _ =>
    (ha.disjoint hb.hull).ite (ha.insert hb) hb).change fun _ => pack_fold _

theorem arms (hf : Ready m x F) (hc : Ready m x C) :
    Ready m x (fun i => Tickets.arms (F i) (C i)) := by
  have hp := hf.keep (fun i s => C i ⊂ s) (fun r _ hs _ => (hc.via r).strict hs)
  exact (hp.image (fun i s => s \ C i) (fun r _ hs _ => hs.diff (hc.via r))).serial.pack

theorem book (k d h r : ℕ) (hf : Ready m x F) (hc : Ready m x C) :
    Ready m x (fun i => listAt (F i) k d h r (C i)) := by
  induction h generalizing I r with
  | zero => exact vac .. 
  | succ h ih =>
    have ha := hf.arms hc
    have hb := ha.hull.biUnion (fun i a =>
      listAt (F i) k d h (nextTol k d r) (Insert.insert a (C i)))
      fun j _ hx _ => ih _ (hf.via j) (hx.insert (hc.via j))
    simp only [listAt]
    exact (hc.setMem hf).ite (hc.zip (vac m x (fun i => A i)).singleton).singleton
      (((fixed m x (tries k d r)).natLe ha.card).ite (hc.zip ha).singleton hb)

end Ready
end Tempo
