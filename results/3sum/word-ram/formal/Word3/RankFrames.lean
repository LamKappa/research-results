import Word3.RankReadScores

/-! A bounded enumeration of coordinate sets. The proof of the cardinality
does not require the evaluator to form a powerset of the ambient dimension.
For fixed n the candidate list has exactly d^n entries. -/

namespace Word3.Rank
open Finset

def coordinateTuples (d : ℕ) : (n : ℕ) → List (Fin n → Fin d)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange d).flatMap fun i =>
      (coordinateTuples d n).map fun t => (Fin.cons i t : Fin (n+1) → Fin d)

theorem coordinateTuples_length (d n : ℕ) : (coordinateTuples d n).length = d^n := by
  induction n with
  | zero => simp [coordinateTuples]
  | succ n ih =>
    simp [coordinateTuples,List.length_flatMap,ih,List.sum_replicate,pow_succ']

theorem coordinateTuples_mem {d n : ℕ} (t : Fin n → Fin d) : t ∈ coordinateTuples d n := by
  induction n with
  | zero =>
    simp only [coordinateTuples,List.mem_singleton]
    exact funext fun i => i.elim0
  | succ n ih =>
    rw [coordinateTuples,List.mem_flatMap]
    exact ⟨t 0,List.mem_finRange _,List.mem_map.mpr ⟨Fin.tail t,ih _,Fin.cons_self_tail t⟩⟩

theorem coordinateTuples_nodup (d n : ℕ) : (coordinateTuples d n).Nodup := by
  have hu : (coordinateTuples d n).toFinset = univ := by ext; simp [coordinateTuples_mem]
  have hc : (coordinateTuples d n).toFinset.card = (coordinateTuples d n).length := by
    rw [hu,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,coordinateTuples_length]
  exact (Multiset.toFinset_card_eq_card_iff_nodup
    (m := (coordinateTuples d n : Multiset (Fin n → Fin d)))).mp hc

def asFrame {d n : ℕ} (t : Fin n → Fin d) : Option (Frame d n) :=
  if h : (univ.image t).card = n then
    let s : Frame d n := ⟨univ.image t,h⟩
    if coord s = t then some s else none
  else none

theorem asFrame_iff {d n : ℕ} {t : Fin n → Fin d} {s : Frame d n} :
    asFrame t = some s ↔ t = coord s := by
  constructor
  · intro h
    unfold asFrame at h
    split at h
    · dsimp only at h
      split at h
      · rename_i ht
        rw [← Option.some.inj h]
        exact ht.symm
      · contradiction
    · contradiction
  · rintro rfl'
    subst t
    have he : univ.image (coord s) = s.val := image_orderEmbOfFin_univ _ _
    have hn : (univ.image (coord s)).card = n := he ▸ s.property
    rw [asFrame,dite_eq_left hn]
    have hs : (⟨univ.image (coord s),hn⟩ : Frame d n) = s := Subtype.ext he
    simp [hs]

def frames (d n : ℕ) : List (Frame d n) := (coordinateTuples d n).filterMap asFrame

theorem frames_nodup (d n : ℕ) : (frames d n).Nodup := by
  apply List.Nodup.filterMap _ (coordinateTuples_nodup d n)
  intro t t' s ht ht'
  exact (asFrame_iff.mp ht).trans (asFrame_iff.mp ht').symm

theorem frames_complete (d n : ℕ) : (frames d n).toFinset = univ := by
  ext s
  simp only [List.mem_toFinset,frames,List.mem_filterMap,mem_univ,iff_true]
  exact ⟨coord s,coordinateTuples_mem _,asFrame_iff.mpr rfl⟩

theorem frames_length (d n : ℕ) : (frames d n).length = d.choose n := by
  rw [← List.toFinset_card_of_nodup (frames_nodup _ _),frames_complete,card_univ,frame_card]

theorem frames_sum {d n : ℕ} (f : Frame d n → ℕ) :
    ((frames d n).map f).sum = ∑ z, f z := by
  rw [← List.sum_toFinset f (frames_nodup _ _),frames_complete]

end Word3.Rank
