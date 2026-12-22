import RP.SF167.TimeFilter
import RP.SF167.Quoted
namespace Tempo
open Finset QCode R67 Parcel

variable {I J : Type} {A B D : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,QCode (D i)] [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    {m : Scale} {x : I → Word} {S : ∀ i,Finset (A i)} {l : ∀ i,List (Mask (D i))}
    {z w : ∀ i,Mask (D i)} {v : ∀ i,Finset (Mask (D i))}

theorem Ready.picks [∀ i,DecidableEq (A i)] (h : Ready m x S) (k : ℕ) :
    Ready m x (fun i => Parcel.picks (S i) k) := by
  induction k with
  | zero => exact (Ready.vac m x A).singleton
  | succ k ih =>
    simp only [Parcel.picks]
    exact (Ready.vac m x A).insert (h.biUnion _ fun r _ ha _ =>
      (ih.via r).image _ (fun t _ hb _ => (ha.via t).insert hb))

theorem Ready.bounded [∀ i,DecidableEq (A i)] (h : Ready m x S) (k : ℕ) :
    Ready m x (fun i => Parcel.bounded (S i) k) :=
  (h.picks k).change fun _ => by ext;rw [bounded_iff,in_picks]

theorem Ready.plusBit {a b : I → Bit} (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => a i+b i) :=
  (ha.xor hb).change fun i => by
    rw [sub_eq_add_neg]
    have he : -(b i)=b i := by rcases bit_cases (b i) with h|h <;> rw [h] <;> decide
    rw [he]

omit [∀ i,DecidableEq (D i)] in
theorem Ready.zeroVec (hu : Ready m x (fun i => (univ:Finset (D i)))) :
    Ready m x (fun i => (0:Mask (D i))) :=
  hu.table (CanCall.fixed m x D (0:Bit))

theorem Ready.plusVec (hu : Ready m x (fun i => (univ:Finset (D i))))
    (hz : Ready m x z) (hw : Ready m x w) : Ready m x (fun i => z i+w i) :=
  hu.table fun ⦃_ _ _⦄ r _ ha =>
    ((hu.via r).readTable (hz.via r) ha).plusBit ((hu.via r).readTable (hw.via r) ha)

theorem Ready.sumVec (hu : Ready m x (fun i => (univ:Finset (D i)))) (hl : Ready m x l) :
    Ready m x (fun i => (l i).sum) := by
  have hz : Ready m x (fun _ => (univ : Finset Bit)) := Ready.fixed ..
  have hp := Capped.table hu (Capped.uni hz)
  have ht : Tame m x (fun i => (0:Mask (D i))) l (fun _ a b => a+b) :=
    hp.tame fun _ _ _ _ => trivial
  apply (hl.induct hu.zeroVec ht (fun r _ _ ha hb _ =>
    (hu.via r).plusVec ha hb)).change
  intro i
  induction l i <;> simp [*]

section
variable {D₀ : Type} [Fintype D₀] [DecidableEq D₀]
omit [DecidableEq D₀] in
theorem with_bits (S : Finset (Mask D₀)) {k : ℕ} (hs : S.card ≤ k) :
    (Parcel.picks (univ:Finset (↥S)) k).image
        (fun a => ∑ i ∈ a, i.val) = alphabet S := by
  ext u
  rw [alphabet,mem_image,mem_image]
  constructor
  · rintro ⟨t,_,rfl⟩
    refine ⟨fun i => if i ∈ t then 1 else 0,mem_univ _,?_⟩
    have he : (univ.filter fun i => i ∈ t)=t := by ext;simp
    conv_rhs => rw [← he,sum_filter]
    exact sum_congr rfl (fun i _ => by by_cases h : i ∈ t <;> simp [h])
  · rintro ⟨f,_,rfl⟩
    let t := univ.filter (fun i => f i=1)
    refine ⟨t,in_picks.mpr ⟨subset_univ _,(card_le_univ t).trans ?_⟩,?_⟩
    · simpa using hs
    unfold t
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by rcases bit_cases (f i) with h|h <;> simp [h]
end

theorem Ready.alphabet (hu : Ready m x (fun i => (univ : Finset (D i))))
    (hv : Ready m x v) (k : ℕ) (hs : ∀ i,(v i).card ≤ k) :
    Ready m x (fun i => Parcel.alphabet (v i)) := by
  have ht := hv.members.picks k
  have hl := ht.image (fun i (a : Finset (↥(v i))) => ∑ b ∈ a,b.val) (by
    intro J j y r a ha _
    have he := ha.serial.map (fun _ => Subtype.val) fun _ _ hb _ => hb.coerce
    exact ((hu.via r).sumVec he).change fun _ => serial_sum ..
    )
  exact hl.change fun i => with_bits _ (hs i)
end Tempo
