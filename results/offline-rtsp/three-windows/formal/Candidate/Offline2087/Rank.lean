import Candidate.Offline2087.Blocks
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment
variable {V : Type} {vs : List V} {g G : Graph V} {D : Side V} {cs : List (Side V)}

def PackedRank (vs : List V) (G : Graph V) (C : Side V) :=
  volume vs C ≤ internal G C + 1
def Sparse (vs : List V) (G : Graph V) (q : Rat) :=
  ∀ S, (∃ v ∈ vs, S v = true) → internal G S + q ≤ volume vs S

theorem internal_le (p : g ⊆ G) (k : g.Nodup) (S : Side V) : internal g S ≤ internal G S :=
  sum_subset k p (fun _ _ => bit_nn _)

theorem internal_append (g b : Graph V) (S : Side V) :
    internal (g++b) S=internal g S+internal b S := sum_append ..

theorem rank_through (cover : partition vs cs) (rank : ∀ C ∈ cs, PackedRank vs G C)
    {xs : List (Side V)} (t : xs.Sublist cs) :
    volume vs (united xs) ≤ sumOn xs (internal G)+xs.length := by
  have h := sumOn_mono xs (f:=volume vs) (g:=fun C => internal G C+1)
    (fun C m => rank C (t.subset m))
  rw [sumOn_add,sumOn_constant,Rat.mul_one,volume_blocks cover t] at h
  exact h

theorem live_count (vs : List V) (D : Side V) (cs : List (Side V)) :
    sumOn cs (live vs D) = ((touched vs D cs).length:Rat) := by
  have e := sumOn_constant (touched vs D cs) 1
  rw [Rat.mul_one] at e
  rw [←e,touched,Join.sum_mask]
  apply sumOn_congr;intro C _
  unfold Join.chooseOn live
  dsimp only
  grind

theorem touch_degree (full : Local vs g)
    (visit : ∀ e ∈ g, D e.1=false ∧ D e.2=false) :
    sumOn cs (degree g) = sumOn (touched vs D cs) (degree g) := by
  rw [touched,Join.sum_mask]
  apply sumOn_congr;intro C _
  unfold Join.chooseOn
  split
  · rfl
  · next t =>
    have h : inside vs C D=true := by grind
    rw [←all_zero g]
    apply sumOn_congr;intro e k
    have s := inside_iff vs C D |>.mp h
    have a := s e.1 (full e k).1
    have b := s e.2 (full e k).2
    have z := visit e k
    unfold crosses;grind

variable [DecidableEq V]

theorem degree_debit (small : g ⊆ G) (nd : g.Nodup) (C : Side V) :
    degree g C + 2*internal G C ≤ sumOn G (edgeDebit C g) := by
  rw [internal,←sum_left,show edgeDebit C g =
      (fun e => (if e ∈ g then bit (crosses C e) else 0)+2*bit (endsIn C e)) by rfl,sumOn_add]
  apply Rat.add_le_add_right.mpr
  have h : degree g C = sumOn g (fun e => if e ∈ g then bit (crosses C e) else 0) :=
    sumOn_congr g (fun e m => (ite_eq_left m).symm)
  rw [h]
  apply sum_subset nd small
  intro e _;split
  · exact bit_nn _
  · exact Rat.le_refl

/-- One proof covers both the tree quotient (q=1) and the union with
one extra edge (q=0). q is paid only on a nonempty touched union. -/
theorem quotient_degree (cover : partition vs cs)
    (big : Local vs G) (thin : g ⊆ G) (nd : g.Nodup)
    (rank : ∀ C ∈ cs, PackedRank vs G C)
    (visit : ∀ e ∈ g, D e.1=false ∧ D e.2=false)
    (seed : ∃ u ∈ vs, D u=false) {q : Rat}
    (sparse : Sparse vs G q) :
    sumOn cs (degree g)+2*q ≤ 2*sumOn cs (live vs D) := by
  let xs := touched vs D cs
  have t : xs.Sublist cs := List.filter_sublist
  have eq := touch_degree (cs:=cs) (g:=g) (fun e k => big _ (thin k)) visit
  rw [eq,live_count]
  have b := rank_through cover rank t
  obtain ⟨v,m,h⟩ := seed
  have k := sparse (united xs) ⟨v,m,whole_vertex cover m h⟩
  have a := sumOn_mono xs (fun C _ => degree_debit thin nd C)
  rw [sumOn_add,sum_left,commute xs G (fun C e => edgeDebit C g e)] at a
  have e := sumOn_mono G (fun e u => edge_debit (g:=g) cover e (big e u) visit)
  rw [sum_left] at e
  change _ ≤ 2*internal G (united xs) at e
  change sumOn xs (degree g)+2*q ≤ 2*(xs.length:Rat)
  change _ ≤ sumOn G (fun e => sumOn xs (fun C => edgeDebit C g e)) at a
  unfold xs at *
  grind

end Offline2087.Quota
