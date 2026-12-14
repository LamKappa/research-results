import Param.Scale

/-! A phase for any integer r. The only legal alternatives are logged
as multisets of opening and reused sizes. Gap.moves realizes every step
on the actual timed input, including a rule choosing to depart early. -/
noncomputable section
namespace OBP.Param.Scale
open Multiset

variable {r : ℕ} {η : ℝ} (d : Scale r η)
  {S : List ℝ → Multiset ℝ → Multiset ℝ → Prop}

/-- Within a block, stop at the first new bin or reuse the bin of b
for all n items. The number h of reused items can be zero. -/
theorem copies (step : ExtendsPhase S) {L E O}
    (start : S (d.b :: L) E O) (full : ∀ z ∈ L, z = d.X) (n : ℕ) :
    (∃ L' h, h < n ∧ S L' (d.y ::ₘ E) (replicate h d.y + O)) ∨
    S ((d.b + n*d.y) :: L) E (replicate n d.y + O) := by
  induction n with
  | zero => right; simpa
  | succ n ih =>
    rcases ih with ⟨L',k,hk,h⟩ | h
    · exact .inl ⟨L',k,Nat.lt_succ_of_lt hk,h⟩
    rcases newestOrFresh step h d.y d.yp d.yunit (fun z hz => (full z hz).symm ▸ d.xy)
      with hs|hs
    · exact .inl ⟨_,n,Nat.lt_succ_self n,hs⟩
    right
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,replicate_succ,cons_add]
    exact hs

/-- At most i blocks have been attempted. An opening y in block j
leaves strictly fewer than j*(r-1) reused y's. -/
theorem blocks (step : ExtendsPhase S) (U : Multiset ℝ)
    (start : S [d.X] (d.u ::ₘ 0) U) (i : ℕ) :
    (∃ L j q, 1 ≤ j ∧ j ≤ i ∧ q < j*(r-1) ∧
      S L (d.y ::ₘ (replicate j d.b + (d.u ::ₘ 0))) (replicate q d.y + U)) ∨
    ∃ L, (∀ z ∈ L, z = d.X) ∧
      S L (replicate i d.b + (d.u ::ₘ 0)) (replicate (i*(r-1)) d.y + U) := by
  induction i with
  | zero => exact .inr ⟨[d.X],by simp,by simpa⟩
  | succ i ih =>
    rcases ih with ⟨L,j,q,hj,hi,hq,s⟩|⟨L,hL,s⟩
    · exact .inl ⟨L,j,q,hj,hi.trans (Nat.le_succ _),hq,s⟩
    have fresh := forceFresh step s d.b d.bp (d.bu.trans d.yunit)
      (fun z hz => (hL z hz).symm ▸ d.xb)
    rcases d.copies step fresh hL (r-1) with ⟨L',h,hh,hs⟩|hs
    · left
      refine ⟨L',i+1,h+i*(r-1),by omega,le_rfl,by rw [Nat.succ_mul]; omega,?_⟩
      rw [replicate_succ,cons_add,replicate_add,add_assoc]
      exact hs
    · right
      have hr : 1 ≤ r := by have := d.band.1; omega
      rw [Nat.cast_sub hr, Nat.cast_one] at hs
      refine ⟨d.X :: L, List.forall_mem_cons.mpr ⟨rfl,hL⟩,?_⟩
      rw [replicate_succ,cons_add,Nat.succ_mul,Nat.add_comm (i*(r-1)),replicate_add,add_assoc]
      exact hs

/-- E stops on the second tiny opening, Y on a medium opening, L on
the final forced b. k and n count tiny reuse items. -/
theorem branches (step : ExtendsPhase S) (start : S [] 0 0)
    (n : ℕ) (hn : ((n:ℝ)+1)*d.u = d.X) :
    (∃ L k, k < n ∧ S L (d.u ::ₘ d.u ::ₘ 0) (replicate k d.u)) ∨
    (∃ L i q, 1 ≤ i ∧ i ≤ r ∧ q < i*(r-1) ∧
      S L (d.y ::ₘ (replicate i d.b + (d.u ::ₘ 0))) (replicate n d.u + replicate q d.y)) ∨
    ∃ L, S L (d.b ::ₘ (replicate r d.b + (d.u ::ₘ 0)))
      (replicate n d.u + replicate (r*(r-1)) d.y) := by
  rcases tinyPrefix step start d.pos (d.uu.trans d.yunit) n with h|h
  · exact .inl h
  right
  rw [hn] at h
  rcases d.blocks step _ h r with ⟨L,i,q,hi,hir,hq,hs⟩|⟨L,hL,hs⟩
  · exact .inl ⟨L,i,q,hi,hir,hq,by rw [add_comm (replicate n d.u)]; exact hs⟩
  right
  rw [add_comm (replicate n d.u)]
  exact ⟨_,forceFresh step hs d.b d.bp (d.bu.trans d.yunit)
    (fun z hz => (hL z hz).symm ▸ d.xb)⟩

end OBP.Param.Scale
