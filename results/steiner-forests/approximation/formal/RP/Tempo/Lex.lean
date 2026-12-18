import RP.Tempo.Segment

namespace Tempo.Bin
open Cell

theorem single_step (a b : ℚ) (l r : List ℚ) :
    (a::l ≤ b::r) ↔ (a < b ∨ a=b ∧ l ≤ r) := by
  rw [le_iff_lt_or_eq,List.cons.injEq,le_iff_lt_or_eq (a:=l)]
  constructor
  · rintro (h | h)
    · cases h with
      | rel _ => exact Or.inl ‹_›
      | cons h => exact Or.inr ⟨rfl,Or.inl h⟩
    exact Or.inr ⟨h.1,Or.inr h.2⟩
  rintro (h|⟨rfl,h|h⟩)
  · exact Or.inl (.rel h)
  · exact Or.inl (.cons h)
  exact Or.inr ⟨rfl,h⟩

def lexStep (j : ℕ) (r : List ℚ) (a : ℚ) (u : List ℚ × Bool) :=
  let v := r.drop (j-(u.1.length+1))
  let d := v.headD 0
  (a::u.1, decide (v ≠ [] ∧ (a<d ∨ a=d ∧ u.2=true)))

def lexTable (j : ℕ) (r l : List ℚ) := l.foldr (lexStep j r) ([],true)

theorem drop_more {α : Type} (r : List α) (k : ℕ) :
    r.drop (k+1)=(r.drop k).tail := by simp

theorem lexTable_ok (j : ℕ) (r l : List ℚ) (hl : l.length≤j) :
    lexTable j r l=(l,decide (l ≤ r.drop (j-l.length))) := by
  induction l with
  | nil =>
    have h : ([]:List ℚ) ≤ r.drop j := by
      rw [le_iff_lt_or_eq]
      cases r.drop j with
      | nil => exact .inr rfl
      | cons => exact .inl (.nil)
    simp [lexTable,h]
  | cons a l ih =>
    obtain hl' := ih (by simp at hl;omega)
    have he : lexTable j r (a::l)=lexStep j r a (lexTable j r l) := rfl
    rw [he,hl']
    have he' : r.drop (j-l.length)=(r.drop (j-(l.length+1))).tail := by
      rw [← drop_more]
      simp at hl
      rw [show j-l.length=j-(l.length+1)+1 by omega]
    simp only [lexStep,he',List.length_cons]
    cases r.drop (j-(l.length+1)) with
    | nil => simp
    | cons b s =>
      by_cases h : l ≤ s <;> simp [single_step,h]

variable {I : Type} {x : I → Cell} {l r : I → List ℚ}

theorem Knows.decision {p : I → Prop} [DecidablePred p] (h : Knows x p) :
    Easy x (fun i => decide (p i)) := h.out.post fun _ => (bit_eq _).symm

theorem Easy.wordLe (h : Easy x l) (g : Easy x r) :
    Knows x (fun i => l i ≤ r i) := by
  let f := fun i => lexStep (l i).length (r i)
  have hb : Short x l (fun _ => ([],true)) f := by
    apply Short.of_bound (h.bound.add (Small.const _ 2))
    intro i t ht
    rw [show t.foldr (f i) ([],true) = _ from lexTable_ok _ _ _ ht.length_le,lengthPair]
    have := digitSize (decide (t ≤ (r i).drop ((l i).length-t.length)))
    have hq := portion ht
    simp only [width]
    omega
  have he : Easy x (fun i => lexTable (l i).length (r i) (l i)) := by
    apply h.iterate (const _ _) hb
    intro J j y u a p ha hp _
    have hv := ((g.via u).cut ((h.count.via u).minus hp.fst.count.succ)).snd
    have hd := hv.head (const _ 0)
    exact (ha.cons hp.fst).pair
      ((hv.empty.neg.and ((ha.ltRat hd).or ((ha.eqRat hd).and hp.snd.bool))).decision)
  apply he.snd.post
  intro i
  rw [lexTable_ok _ _ _ le_rfl,Nat.sub_self,List.drop_zero]
  exact bit_eq _

theorem Easy.wordEq (h : Easy x l) (g : Easy x r) :
    Knows x (fun i => l i = r i) :=
  ((h.wordLe g).and (g.wordLe h)).iff fun _ => le_antisymm_iff.symm

end Tempo.Bin
