import RP.SF167.TimeLattice
import RP.Tempo.Domain
namespace Tempo
open Finset QCode

def Capped {I : Type} (m : Scale) (x : I → Word) {A : I → Type} [∀ i,QCode (A i)]
    (p : ∀ i,A i → Prop) :=
  ∃ n : I → ℕ,Small (fun i => m.size (x i)) n ∧ ∀ i a,p i a → room m a ≤ n i

variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word} {p : ∀ i,A i → Prop} {q : ∀ i,B i → Prop}
    {r : ∀ i,A i → Prop} {a : ∀ i,A i} {l : ∀ i,List (A i)}
    {S : ∀ i,Finset (A i)} {n : I → ℕ}

namespace Capped

theorem shrink (h : Capped m x p) (he : ∀ i b,r i b → p i b) :
    Capped m x r :=
  let ⟨n,hn,hp⟩ := h
  ⟨n,hn,fun i b h => hp i b (he i b h)⟩

theorem pair (hp : Capped m x p) (hq : Capped m x q) :
    Capped m x (fun i (w : A i × B i) => p i w.1 ∧ q i w.2) := by
  obtain ⟨u,hu,ha⟩ := hp
  obtain ⟨v,hv,hb⟩ := hq
  refine ⟨_,((Small.const _ 4).add ((Small.const _ 2).mul hu)).add hv,?_⟩
  intro i w hw
  exact (room.pair_le m w.1 w.2).trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ha i w.1 hw.1)) _) (hb i w.2 hw.2))

theorem list (hp : Capped m x p) (hn : Small (fun i => m.size (x i)) n) :
    Capped m x (fun i (l : List (A i)) => l.length ≤ n i ∧ ∀ a ∈ l,p i a) := by
  obtain ⟨u,hu,ha⟩ := hp
  exact ⟨_,hn.mul ((Small.const _ 4).add ((Small.const _ 2).mul hu)),
     fun i t h => (room.total m (l:=t) (x:=u i) (fun a he => ha i a (h.2 a he))).trans
       (Nat.mul_le_mul_right _ h.1)⟩

theorem sets (hp : Capped m x p) (hn : Small (fun i => m.size (x i)) n) :
    Capped m x (fun i (l : Finset (A i)) => l.card ≤ n i ∧ ∀ a ∈ l,p i a) := by
  obtain ⟨u,hu,ha⟩ := hp.list hn
  exact ⟨u,hu,fun i t h => ha i t.serial ⟨(length_serial _).le.trans h.1,
    fun _ he => h.2 _ (mem_serial.mp he)⟩⟩

theorem tape (h : Ready m x l) : Capped m x (fun i v => v ∈ l i) :=
  ⟨_,h.space,fun _ _ he => room.member m he⟩

theorem items (h : Ready m x S) : Capped m x (fun i v => v ∈ S i) :=
  ⟨_,h.space,fun i _ he => room.member m (l:=(S i).serial) (mem_serial.mpr he)⟩

theorem uni [∀ i,Fintype (A i)] (h : Ready m x (fun i => (univ : Finset (A i)))) :
    Capped m x (fun i (_ : A i) => True) :=
  (items h).shrink fun _ _ _ => mem_univ _

theorem field [∀ i,Fintype (A i)] (h : Ready m x (fun i => (univ : Finset (A i)))) :
    Capped m x (fun i (_ : Finset (A i)) => True) :=
  let ⟨u,hu,ha⟩ := ready_domain m x h
  ⟨u,hu,fun i b _ => ha i b⟩

theorem table [∀ i,Fintype (A i)] (h : Ready m x (fun i => (univ : Finset (A i))))
    (hq : Capped m x q) : Capped m x (fun i (f : A i → B i) => ∀ a,q i (f a)) := by
  obtain ⟨u,hu,ha⟩ := hq.list h.serial.lengthBound
  refine ⟨u,hu,fun i f he => ha i ((univ : Finset (A i)).serial.map f) ⟨?_,?_⟩⟩
  · exact (List.length_map ..).le
  intro v hv
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
  exact he _

theorem chart {d : I → Chart} (hd : Small (fun i => m.size (x i)) (fun i => (d i).bits)) :
    Capped m x (fun i (v:ℚ) => (d i).accepts m v) :=
  ⟨_,(Small.const _ 6).add ((Small.const _ 4).mul hd),fun _ _ h => h.room_le⟩

omit [∀ i,QCode (A i)] in
theorem tame {f : ∀ i,A i → B i → B i} {v : ∀ i,B i}
    (h : Capped m x q)
    (he : ∀ i t,t <:+ l i → q i (t.foldr (f i) (v i))) :
    Tame m x v l f :=
  let ⟨_,hu,ha⟩ := h
  Tame.within hu (fun i t ht => ha i _ (he i t ht))

theorem iterations {f : ∀ i,B i → B i} {v : ∀ i,B i}
    (h : Capped m x q) (hl : Ready m x l) (hv : Ready m x v)
    (he : ∀ i t,t ≤ (l i).length → q i ((f i)^[t] (v i)))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (b : (i:J) → B (j i)),
      Ready m y b → (∀ i,q (j i) (b i)) → Ready m y (fun i => f (j i) (b i))) :
    Ready m x (fun i => (f i)^[(l i).length] (v i)) := by
  obtain ⟨_,hu,ha⟩ := h
  apply hl.repeat hv hu (fun i t ht => ha i _ (he i t ht))
  intro J j y r b hb hq
  refine body r b hb ?_
  intro i
  obtain ⟨t,ht,hb⟩ := hq i
  rw [hb]
  exact he _ _ ht.le
end Capped
end Tempo
