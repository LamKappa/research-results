import Word3.RankZeroMemory
import Word3.RankNested

/-! State that is carried across a changing number of projection rows.
Local bucket identifiers need only preserve equality. Algebraic labels
are stored separately for all original positions, including duplicates. -/

namespace Word3.Rank.Deploy
open Word3.Ram Carry Collision Grouped Packed
variable {p k a b c s w : ℕ} [hp : Fact p.Prime] {J : Job p k} {m u : Store}

structure KeyMap {A T : Type} [DecidableEq A] (m : Store) (items : List A)
    (tag : A → T) (start : ℕ) : Prop where
  encoded : ∃ key, Partition.Codes items.toFinset tag key items.length ∧
    Partition.data m start items key

theorem KeyMap.move {A T : Type} [DecidableEq A] {items : List A} {tag : A → T}
    (h : KeyMap m items tag a) (he : ∀ i, a ≤ i → i < a+items.length → u i = m i) :
    KeyMap u items tag a := by
  obtain ⟨f,hf,hd⟩ := h.encoded
  exact ⟨f,hf,Partition.data_move hd he⟩

theorem KeyMap.initial {A T : Type} [DecidableEq A] {items : List A} {tag : A → T}
    (nd : items.Nodup) (ht : ∀ i j, tag i = tag j) (he : ∀ i < items.length, m (a+i) = 0) :
    KeyMap m items tag a := by
  refine ⟨fun _ => 0,?_,fun i => by simpa using he i.val i.isLt⟩
  have h := Partition.singleton_codes items.toFinset tag ht
  rwa [List.toFinset_card_of_nodup nd] at h

namespace Job

variable (J : Job p k)

structure Classes (P : Plan p J.dim a b) (m : Store) : Prop where
  left : KeyMap m (unique J.x.A) (P.full ∘ J.D.x) J.ids
  right : KeyMap m (unique J.x.B) (P.full ∘ J.D.y) (J.ids+J.n)
  target : KeyMap m (unique J.x.C) (P.full ∘ J.D.z) (J.ids+2*J.n)

def HCode (P : Plan p J.dim a b) (i : Fin J.total) := pack (P.high (J.all i))
def DCode (b c : ℕ) (P : Plan p J.dim a (b+c)) (i : Fin J.total) :=
  pack (middleMap b c P (J.all i))
def TCode (b c : ℕ) (P : Plan p J.dim a (b+c)) (i : Fin J.total) :=
  pack (tailMap b c P (J.all i))

structure Labels (b c : ℕ) (P : Plan p J.dim a (b+c)) (m : Store) : Prop where
  high : ∀ i : Fin J.total, m (J.O+i.val) = ↑(J.HCode P i)
  middle : ∀ i : Fin J.total, m (J.O+J.total+i.val) = ↑(J.DCode b c P i)
  tail : ∀ i : Fin J.total, m (J.O+2*J.total+i.val) = ↑(J.TCode b c P i)

structure Counters (_J : Job p k) (a b c : ℕ) (m : Store) : Prop where
  high : m (header k+8) = a
  middle : m (header k+9) = b
  tail : m (header k+10) = c
  hsize : m (header k+24) = ↑(p^a)
  dsize : m (header k+25) = ↑(p^b)
  tsize : m (header k+26) = ↑(p^c)

structure State (b c : ℕ) (P : Plan p J.dim a (b+c)) (m : Store) : Prop where
  fixed : J.Cache m
  offsets : J.Offsets m
  ids : J.Classes P m
  labels : J.Labels b c P m
  counts : J.Counters a b c m

variable {J} {P : Plan p J.dim a (b+c)}

theorem Classes.move {Q : Plan p J.dim a b} (h : J.Classes Q m)
    (valid : J.Valid) (reg : J.Regions s w)
    (he : ∀ i, J.ids ≤ i → i < J.positions → u i = m i) :
    J.Classes Q u := by
  have ha := (primaries_length J.x.A).trans valid.admissible.lengthA
  have hb := (primaries_length J.x.B).trans valid.admissible.lengthB
  have hc := (primaries_length J.x.C).trans valid.admissible.lengthC
  have ht := reg.idEnd
  constructor
  · exact h.left.move (fun i hi hj => he _ hi (by simp only [unique,List.length_map] at hj;omega))
  · exact h.right.move (fun i hi hj => he _ (by omega) (by simp only [unique,List.length_map] at hj;omega))
  · exact h.target.move (fun i hi hj => he _ (by omega) (by simp only [unique,List.length_map] at hj;omega))

theorem Labels.move (h : J.Labels b c P m)
    (he : ∀ i, J.O ≤ i → i < J.M → u i = m i) : J.Labels b c P u := by
  have := J.matrix_layout
  exact ⟨fun i => (he _ (by omega) (by omega)).trans (h.high i),
    fun i => (he _ (by omega) (by omega)).trans (h.middle i),
    fun i => (he _ (by omega) (by omega)).trans (h.tail i)⟩

omit hp in
theorem Counters.move (h : J.Counters a b c m)
    (he : ∀ i, header k ≤ i → i < header k+33 → u i = m i) : J.Counters a b c u := by
  obtain ⟨ha,hb,hc,hA,hB,hC⟩ := h
  constructor <;> apply Eq.trans (he _ (by omega) (by omega)) <;> assumption

def static (J : Job p k) (i : ℕ) :=
  (22 ≤ i ∧ i < 34) ∨ i=45 ∨ i=49 ∨ (header k ≤ i ∧ i < J.tmp)

theorem State.move (h : J.State b c P m) (valid : J.Valid) (reg : J.Regions s w)
    (he : ∀ i, J.static i → u i = m i) : J.State b c P u := by
  have ord := reg.order
  have stable : J.preserve m u := by
    intro i hi
    unfold retainedSlot inputSlot at hi
    exact he _ (by unfold static;omega)
  refine ⟨h.fixed.move valid reg stable, offsets_move reg valid h.offsets ?_,
    h.ids.move valid reg ?_, h.labels.move ?_,h.counts.move ?_⟩ <;>
    exact fun i hi hj => he _ (by unfold static;omega)

end Job
end Word3.Rank.Deploy
