import RP.Tempo.LabelsOut
namespace Tempo.Bin
open QCode Cell R85 Write
variable {I : Type} {x : I → Cell} {a : I → ℕ} {q : I → ℚ}
    {u : I → Token} {l : I → List Token}

theorem asRank (n : ℕ) : widthOf (n+1)=rank n :=
  le_antisymm ((width_iff ..).mpr (power n))
    ((rank_iff ..).mpr ((width_iff ..).mp le_rfl))

theorem binary (n : ℕ) : Wire.binary (rank n) n=n.bits := by
  simpa only [rank,decode_bits] using Source.roundTrip n.bits

theorem counting (l : List Bool) :
    l.map (fun _ => true) ++ [false]=Wire.count l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.cons_append,ih,List.length_cons,Wire.count]

theorem Easy.natural (ha : Easy x a) :
    Easy x (fun i => Wire.nat (a i)) := by
  have hl := ha.digits
  have ht := hl.map (fun _ _ => true) (fun _ _ _ _ => Easy.const _ true)
  exact ((ht.append (Easy.const _ [false])).append hl).post fun _ => by
    rw [Wire.nat,asRank,binary,counting];rfl

theorem Knows.decideIt {p : I → Prop} [DecidablePred p] (h : Knows x p) :
    Easy x (fun i => decide (p i)) :=
  h.out.post fun _ => (bit_eq _).symm

theorem Easy.writeRat (h : Easy x q) :
    Easy x (fun i => Wire.rat (q i)) :=
  h.num.negative.decideIt.cons (h.num.abs.natural.append h.den.natural)

theorem Easy.outputToken (h : Easy x u) :
    Easy x (fun i => Write.put (u i)) :=
  (h.fst.eqRat (Easy.const x 0)).ite h.snd.num.abs.natural
    ((h.fst.eqRat (Easy.const x 1)).ite h.snd.writeRat
      (h.snd.eqRat (Easy.const x 1)).decideIt.singleton)

theorem concatenate {α : Type} [Form α] (l : List (List α)) :
    length (l.foldr (· ++ ·) []) ≤ length l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.foldr_cons,lengthAppend,lengthCons];omega

theorem Easy.concat {α : Type} [Form α] {l : I → List (List α)} (h : Easy x l) :
    Easy x (fun i => (l i).flatten) := by
  have ht : Short x l (fun _ => []) (fun _ => (· ++ ·)) :=
    Short.of_bound h.bound (fun _ _ he => (concatenate _).trans (portion he))
  refine (h.iterate (Easy.const x []) ht (fun _ _ _ ha hb _ => ha.append hb)).post ?_
  intro i;induction l i <;> simp [*]

theorem split_all {α : Type} [QCode α] (l : List α) {n : ℕ} (h : l.length≤n) :
    chunks n (word l)=l.map word := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [word_cons,chunks,ite_eq_right (by simp [Tempo.pair,QCode.link]),first_pair,
        rest_pair,ih (Nat.le_of_succ_le_succ h),List.map_cons]

def restorePair (w : Word) := ((first w).headD 0,(rest w).headD 0)

theorem Easy.readSymbols (hl : Easy x (fun i => word (l i))) :
    Easy x l := by
  have ht := hl.cutWords.map (fun _ => restorePair) fun _ _ hv _ =>
    (hv.firstField.head (Easy.const _ 0)).pair (hv.nextField.head (Easy.const _ 0))
  apply ht.post
  intro i
  have hc : (l i).length ≤ (word (l i)).length := by
    have h := room.count .cells (l i)
    have eq (w : Word) : Scale.cells.size w=w.length := by
      induction w with
      | nil => rfl
      | cons a w ih => rw [Scale.more,ih,List.length_cons,Nat.add_comm];rfl
    exact h.trans_eq (eq _)
  rw [split_all _ hc,List.map_map]
  exact List.map_id _

theorem Easy.outputs (hl : Easy x (fun i => word (l i))) :
    Easy x (fun i => Write.send (l i)) :=
  (hl.readSymbols.map (fun _ => Write.put) (fun _ _ hv _ => hv.outputToken)).concat.post
    fun _ => (List.flatMap_def ..).symm
end Tempo.Bin
