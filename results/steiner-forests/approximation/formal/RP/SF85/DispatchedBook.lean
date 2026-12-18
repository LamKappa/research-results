import RP.SF85.BillLevel
namespace R85.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D}
    {L S T B A N J K H M W : Finset I} {F G : Finset E} {x v w z p₀ t₀ : V} {i j : I}
    {u y tax : I → ℚ} {k h c t b d e β : ℚ} {q : V → V → ℚ}
    {n m l f r : ℕ} {X Y Z U : Finset V} {s : I → Bool → V}
open Net

namespace Bucket
variable [Fintype E]  {j₀ : I → ℕ}


def negative (u : I → ℚ) (t : Spec V I) :=
  t.2.2.2 < ∑ i ∈ t.2.2.1, u i

def Clear (u : I → ℚ) (ls : List (Finset (Spec V I))) :=
  ∀ U ∈ ls, ∀ t ∈ U, ¬negative u t

theorem nonnegative_board (hd : Desk g a u L h q) (hsep : Disjoint L S)
    (tax : I → ℚ) (hb : 0 ≤ b) (hh : h ≤ 2*b) (ht : 0 ≤ t) (htax : ∀ i ∈ S, t ≤ tax i)
    (hm : 2*b ≤ (l:ℚ)*t) (r n : ℕ)
    (hp : ∀ j ∈ pieces g a S q h b r n, ¬negative u j) :
    Book g a L S u h b t l (device (pieces g a S q h b r n) u tax) := by
  have gain : ∀ j ∈ pieces g a S q h b r n, (∑ i ∈ j.2.2.1, u i) ≤ j.2.2.2 :=
    fun _ hj => le_of_not_gt (hp _ hj)
  refine ⟨hd.fee,hb,hh,ht,hm,?_,?_,?_⟩
  · rintro ⟨⟨x,y,B,c⟩,hj⟩
    exact (in_pieces.mp hj).1
  · rintro ⟨⟨x,y,B,c⟩,hj⟩ ⟨i,hi⟩
    have hB : B ⊆ S := (in_pieces.mp hj).1
    have ha : t ≤ ∑ v ∈ B, tax v := (htax _ (hB hi)).trans
      (single_le_sum (fun _ hv => ht.trans (htax _ (hB hv))) hi)
    exact ha.trans (le_add_of_nonneg_left (sub_nonneg.mpr (gain _ hj)))
  · rintro H ⟨⟨x,y,B,c⟩,hj⟩
    obtain ⟨X,hX,hw,hy,h1,h2⟩ := evaluate hd hj
    have hB : B ⊆ S := (in_pieces.mp hj).1
    have hd' := hsep.mono_right hB
    have htax' : 0 ≤ ∑ v ∈ B, tax v := sum_nonneg fun _ hv => ht.trans (htax _ (hB hv))
    refine ⟨add_nonneg (sub_nonneg.mpr (gain _ hj)) htax',hd',?_,h1,h2⟩
    intro P hx hf
    obtain ⟨Q,hq,_,hc⟩ := hX.run hw hd' hx hy hf
    exact ⟨Q,hq,hc.trans (add_le_add (le_add_of_nonneg_right htax') le_rfl)⟩


end Bucket
end
end R85.Parcel

