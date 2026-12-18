import RP.SF85.ShipCounter
namespace R85.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m : Bucket.Dial} {n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}

open Bucket Net
variable {y₀ : I → ℚ} {j₀ : I → ℕ} {ls : List (Finset (Spec V I))}


def Expedited (g : Net V E D) (a : I → Pouch D) (u : I → ℚ) (S : Finset I)
    (ls : List (Finset (Spec V I))) (F : Finset E) (A : Finset I) :=
  A ⊆ S ∧ (∀ i ∈ A, Known g a F i) ∧
  ∃ board ∈ ls, ∃ x y B c, (x,y,B,c) ∈ board ∧
    c < (∑ i ∈ B, u i) ∧ B ⊆ A ∧ g.walk F x y ∧
    R85.p*g.bill F-(∑ i ∈ A, u i) ≤ c-(∑ i ∈ B, u i)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq I] in
omit [QCode V] [QCode I] in
theorem Expedited.profit (h : Expedited g a u S ls F A) :
    R85.p*g.bill F < ∑ i ∈ A, u i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h1,_,_,h2⟩ := h
  exact sub_neg.mp (h2.trans_lt (sub_neg.mpr h1))

structure Cargo (E I : Type) where
  items : Finset E
  names : Finset I
  ticks : ℕ

def loadOut (e : Receipt g a H) : Cargo E I := ⟨e.out.material,e.out.claims,e.ticks⟩
def firstBudget (m : Dial) (L : Finset I) :=
  lengthBound m + overhead m L * (1+L.card)

omit [DecidableEq I] in
omit [QCode I] in
theorem first_mono (m : Dial) (hs : L ⊆ S) : firstBudget m L ≤ firstBudget m S :=
  Nat.add_le_add_left (Nat.mul_le_mul (overhead_mono _ hs)
    (Nat.add_le_add_left (card_le_card hs) _)) _

def alert (q : V → V → ℚ) (y₀ : I → ℚ) (m : Dial) (L S : Finset I)
    (rt : Router g a) (z : Spec V I) : Cargo E I :=
  let x := z.1
  let fill := fulfill q (top m y₀ L) (radius m y₀ S) (lengthBound m) rt
    x z.2.1 z.2.2.1 z.2.2.2
  loadOut (fill {x} (beginAt g a {x}))

def AlertOK (g : Net V E D) (a : I → Pouch D) (u : I → ℚ) (S : Finset I) (m : Dial)
    (ls : List (Finset (Spec V I))) (d : Cargo E I) :=
  ¬Clear u ls ∧ Expedited g a u S ls d.items d.names ∧ d.ticks ≤ firstBudget m S

omit [QCode I] in
theorem alert_ok {j : Spec V I} (hd : Delivers g a L u (top m y₀ L) q (overhead m L) rt)
    (hs : Disjoint L S)
    (hj : j ∈ primitive g a y₀ m L S q) (hn : negative u j) (ls : List (Finset (Spec V I))) :
    AlertOK g a u (L ∪ S) m (primitive g a y₀ m L S q :: ls) (alert q y₀ m L S rt j) := by
  obtain ⟨x,y,B,c⟩ := j
  have hB : B ⊆ S := (in_pieces.mp hj).1
  let P := beginAt g a {x}
  let e := fulfill q (top m y₀ L) (radius m y₀ S) (lengthBound m) rt
    x y B c {x} P
  obtain ⟨hq,hb,hp,ht⟩ := fulfill_ok hd hj (hs.mono_right hB)
    (P:=P) (starts _ _ (mem_singleton_self _)) (disjoint_empty_right B)
  have hj' : e.out.claims ⊆ L ∪ B := by simpa [P,beginAt,e,radius] using hq.only
  have h4 : joinsPaid P e.out=0 := by rw [joinsPaid,one_start,one_start]; simp
  have h5 : debit u P=0 := by simp [P,beginAt,debit]
  change charge u P e.out ≤ _ + _ * joinsPaid P e.out at hp
  rw [charge,h4,h5,sub_zero,mul_zero,add_zero] at hp
  refine ⟨fun h => h _ (List.mem_cons_self ..) _ hj hn,
    ⟨hj'.trans (union_subset_union (Subset.refl _) hB),e.out.serve,_,List.mem_cons_self ..,
      x,y,B,c,hj,hn,hb,hq.path,hp⟩,?_⟩
  have hh := ht (L ∪ S) (union_subset_union (Subset.refl _) hB)
  have he : potential P (L ∪ S) = 1+(L ∪ S).card := by
    rw [potential,one_start];simp [P,beginAt]
  rw [he] at hh
  exact (Nat.le_add_right _ _).trans (hh.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (overhead_mono m subset_union_left)) _))

omit [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype E] in
omit [QCode V] in
omit [QCode I] in
theorem AlertOK.inherit {d : Cargo E I} (h : AlertOK g a u L m ls d)
    (U : Finset (Spec V I)) (hs : L ⊆ S) : AlertOK g a u S m (U::ls) d := by
  obtain ⟨hn,⟨h1,h2,V,hv,h3⟩,ht⟩ := h
  exact ⟨fun hc => hn (fun _ he => hc _ (List.mem_cons_of_mem _ he)),
    ⟨h1.trans hs,h2,V,List.mem_cons_of_mem _ hv,h3⟩,ht.trans (first_mono _ hs)⟩
end
end R85.Parcel.Dispatch

