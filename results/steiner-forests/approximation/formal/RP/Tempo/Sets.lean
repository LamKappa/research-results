import RP.Tempo.Insertion
namespace Tempo
open QCode Finset
variable {I : Type} {A B : I → Type} {m : Scale}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] {x : I → Word}
    {S T : (i:I) → Finset (A i)} {a : (i:I) → A i}

namespace Ready
theorem asSet (h : Ready m x (fun i => (S i).serial)) : Ready m x S := h

theorem vac (m : Scale) (x : I → Word) (A : I → Type) [∀ i,QCode (A i)] :
    Ready m x (fun i => (∅ : Finset (A i))) :=
  asSet ((Ready.nil m x A).change fun _ => serial_empty.symm)

theorem singleton (h : Ready m x a) :
    Ready m x (fun i => ({a i} : Finset (A i))) :=
  asSet ((h.cons (Ready.nil m x A)).change fun _ => (serial_singleton _).symm)

theorem insert [∀ i,DecidableEq (A i)] (h : Ready m x a) (hs : Ready m x S) :
    Ready m x (fun i => Insert.insert (a i) (S i)) :=
  asSet ((h.put hs.serial).change fun _ => put_set ..)

theorem union [∀ i,DecidableEq (A i)] (hs : Ready m x S) (ht : Ready m x T) :
    Ready m x (fun i => S i ∪ T i) :=
  (hs.serial.append ht.serial).toSet.change fun _ => by ext;simp

theorem setMem (h : Ready m x a) (hs : Ready m x S) :
    Judge m x (fun i => a i ∈ S i) :=
  (h.mem hs.serial).iff fun _ => mem_serial

theorem inhabited (h : Ready m x S) : Judge m x (fun i => (S i).Nonempty) :=
  h.serial.isEmpty.neg.iff fun _ => by rw [serial_eq_nil,nonempty_iff_ne_empty]

theorem keep (h : Ready m x S) (p : ∀ i,A i → Prop) [∀ i,DecidablePred (p i)]
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready m y a → (∀ i,a i ∈ S (j i)) → Judge m y (fun i => p (j i) (a i))) :
    Ready m x (fun i => (S i).filter (p i)) :=
  asSet ((h.serial.filter p (fun r b hb hmem => body r b hb (fun i =>
    mem_serial.mp (hmem i)))).change fun _ => serial_filter ..)

theorem forAll (h : Ready m x S) (p : ∀ i,A i → Prop)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready m y a → (∀ i,a i ∈ S (j i)) → Judge m y (fun i => p (j i) (a i))) :
    Judge m x (fun i => ∀ a ∈ S i,p i a) := by
  classical
  apply (h.keep (fun i a => ¬p i a)
    (fun r a ha he => (body r a ha he).neg)).inhabited.neg.iff
  intro i
  simp [Finset.Nonempty]

theorem sub (hs : Ready m x S) (ht : Ready m x T) :
    Judge m x (fun i => S i ⊆ T i) := by
  have := hs.forAll (fun i a => a ∈ T i) (fun r _ ha _ => ha.setMem (ht.via r))
  exact this.iff fun _ => by simp only [Finset.subset_iff]

theorem strict (hs : Ready m x S) (ht : Ready m x T) :
    Judge m x (fun i => S i ⊂ T i) :=
  ((hs.sub ht).and (ht.sub hs).neg).iff fun _ => Finset.ssubset_def.symm

theorem diff [∀ i,DecidableEq (A i)] (hs : Ready m x S) (ht : Ready m x T) :
    Ready m x (fun i => S i \ T i) :=
  (hs.keep (fun i a => a ∉ T i) (fun r _ ha _ => (ha.setMem (ht.via r)).neg)).change
    fun _ => by ext;simp

theorem inter [∀ i,DecidableEq (A i)] (hs : Ready m x S) (ht : Ready m x T) :
    Ready m x (fun i => S i ∩ T i) :=
  (hs.keep (fun i a => a ∈ T i) (fun r _ ha _ => ha.setMem (ht.via r))).change
    fun _ => by ext;simp

theorem disjoint [∀ i,DecidableEq (A i)] (hs : Ready m x S) (ht : Ready m x T) :
    Judge m x (fun i => Disjoint (S i) (T i)) :=
  ((hs.inter ht).eq (vac m x A)).iff fun _ => Finset.disjoint_iff_inter_eq_empty.symm

theorem image [∀ i,DecidableEq (B i)] (h : Ready m x S) (f : ∀ i,A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready m y a → (∀ i,a i ∈ S (j i)) → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (S i).image (f i)) :=
  (h.serial.map f (fun r b hb he =>
    body r b hb (fun i => mem_serial.mp (he i)))).toSet.change fun _ => by ext;simp

end Ready
end Tempo
