import RP.SF167.TimeUniverse
namespace Tempo
open R67 R67.Parcel R67.Parcel.Dispatch Finset QCode
variable {I J : Type} {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {V T G : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (T i)] [∀ i,QCode (G i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (T i)] [∀ i,DecidableEq (G i)]
    {z : ∀ i, Device (V i) (T i) (G i)}
    {k : ℕ} {w : ∀ i, Memory (G i) k}
    {u v : ∀ i,V i} {a : ∀ i,G i}


omit [(i : I) → DecidableEq (T i)] in
theorem Ready.assign {A : Type} [QCode A] [Fintype A] (f : ∀ i,A → T i)
    (h : ∀ b, Ready m x (fun i => f i b)) : Ready m x f :=
  Ready.fixedMap (univ : Finset A).serial f h

structure Circuit (m : Scale) (x : I → Word) (z : ∀ i,Device (V i) (T i) (G i)) : Prop where
  src : CanCall m x (fun i => (z i).src)
  dst : CanCall m x (fun i => (z i).dst)
  keys : CanCall m x (fun i a => ((z i).info a).keys)
  value : CanCall m x (fun i a => ((z i).info a).price)

namespace Circuit
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (T i)] [(i : I) → DecidableEq (G i)] in
theorem via (h : Circuit m x z) (r : Refines m x y j) : Circuit m y (fun i => z (j i)) :=
  ⟨h.src.via r,h.dst.via r,h.keys.via r,h.value.via r⟩

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (T i)] [(i : I) → DecidableEq (G i)] in
theorem fee (h : Circuit m x z) :
    CanCall m x (fun i => (z i).fee) := by
  intro J j y r l hl
  have hz := hl.map (fun i a => ((z (j i)).info a).price) (fun q b hb _ => h.value (r.comp q) b hb)
  exact hz.sum.change fun _ => by simp [Device.fee,Parcel.price,Function.comp_def]

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (T i)] in
omit [(i : I) → DecidableEq (G i)] in
theorem shift (h : Circuit m x z) (hw : Ready m x w) (ha : Ready m x a) :
    Ready m x (fun i => Parcel.shift (z i).info (a i) (w i)) := by
  apply (h.keys.atValue ha).inhabited.ite _ hw
  apply Ready.assign
  intro v
  by_cases hv : v.val=0
  · exact ha.some.change fun _ => (ite_eq_left hv).symm
  let l : Fin k := ⟨v.val-1,by omega⟩
  exact ((Ready.fixed m x (univ:Finset (Fin k))).readTable hw (Ready.fixed _ _ l)).change
    fun _ => (ite_eq_right hv).symm

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (G i)] in
theorem permits [∀ i,Fintype (G i)] (h : Circuit m x z)
    (hu : Ready m x (fun i => (univ:Finset (G i))))
    (hw : Ready m x w) (ha : Ready m x a) :
    Judge m x (fun i => Accept (z i).info (w i) (a i)) := by
  apply Judge.allFixed
  intro b
  have hh := (Ready.fixed m x (univ:Finset (Fin k))).readTable hw (Ready.fixed _ _ b)
  have ht := hu.forAll
    (fun i e => w i b=some e → Disjoint ((z i).info e).keys ((z i).info (a i)).keys)
    (fun r e he _ => ((hh.via r).eq he.some).imp ((h.keys r e he).disjoint
      ((h.keys.atValue ha).via r)))
  exact ht.iff fun _ => by simp

omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (T i)] [(i : I) → DecidableEq (G i)] in
theorem cheapest (h : Circuit m x z) {U : ∀ i,Finset (List (G i))} (hu : Ready m x U) :
    Ready m x (fun i => Dispatch.least (z i) (U i)) := by
  apply hu.serial.isEmpty.cases
  · apply (Ready.vac m _ _).change
    intro i;rw [Dispatch.least,i.property]
  let p := fun i => (U i).serial≠[]
  have ht := hu.serial.restrict p
  have hv := ht.head (fun i => i.property)
  have hr := h.fee.via (j:=Subtype.val) (y:=fun i : Subtype p => x i) (Fast.self ..)
  apply (ht.tail.cheapest hr hv).singleton.change
  intro i
  have he : (U i.val).serial ≠ [] := i.property
  conv_rhs => rw [Dispatch.least,← List.cons_head_tail he]
end Circuit
end Tempo
