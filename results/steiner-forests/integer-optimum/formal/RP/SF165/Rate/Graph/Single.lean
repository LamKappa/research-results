import RP.SF165.Rate.Graph.View
import RP.SF165.Rate.Graph.Prices

namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical

variable {V X E D : Type} [DecidableEq X] [DecidableEq D] [Fintype D] [DecidableEq E]
  {F A P : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {G : Ends X ↥A} {h : ↥A} {g : Net V E D}

def tariff (G : Ends X ↥A) (R : Finset D) (s : E → Mask D) (h : ↥A) :=
  readCost (labels R s A) (useRate G (labels R s A) h)

theorem View.open_bridge [Fintype X] (q : View F s R r A G h) (hr : g.Routing P F s) :
    ∃ μ, OnNames g P F s R r (tariff G R s h) μ ∧
      μ.Supports (fun z => ∀ i ∈ spine (labels R s A) h, pair (s i.val) z = 0) ∧
      ∀ i : ↥A, μ.avg (oddVal (s i.val)) = useRate G (labels R s A) h i := by
  let v := labels R s A
  obtain ⟨p,hp,hx⟩ := q.code.open_bridge h
  have hh : p.Supports (fun f => f (clip R (s r)) = 1) :=
    fun j hj => (congrArg (p.out j) q.anchor.symm).trans (hp j hj).1
  have hu (i : ↥A) : p.avg (fun f => oneBit (f (v i))) = tariff G R s h (v i) :=
    (hx i).trans (readCost_apply q.code.unique _ i).symm
  refine ⟨p.map (names R),on_names hr q.represented
      (readCost_zero q.code.nonzero _) p hh hu,?_,?_⟩
  · intro j hj i hi
    exact (names_eq _ _ _).trans ((hp j hj).2 _ hi)
  intro i
  rw [Law.map_avg]
  simpa only [oddVal,names_eq,labels] using hx i

def baseSpace (R : Finset D) (B : Finset (Mask D)) := rows (clip R) B

omit [Fintype D] in
theorem baseSpace_map (R : Finset D) (B : Finset (Mask D)) :
    (rows id B).map (clip R) = baseSpace R B := by
  rw [map_rows];rfl

structure Base (v : ↥A → Mask D) (R : Finset D) (h : ↥A) (B : Finset (Mask D)) : Prop where
  root : v h ∈ baseSpace R B
  named : ∀ z ∈ B, ∃ i ∈ rim v h,v i=clip R z

theorem View.from_targets (q : View F s R r A G h) {S : Finset (Mask D)}
    (ht : targets s F r S) (hf : faithful (clip R) (rows id (insert (s r) S))) :
    Base (labels R s A) R h (insert (s r) S) := by
  constructor
  · rw [q.anchor]
    exact row_mem (clip R) (mem_insert_self ..)
  intro z hz
  rcases mem_insert.mp hz with he|hu
  · subst z; exact ⟨h,mem_rim.mpr (.inl rfl),q.anchor⟩
  obtain ⟨hn,he,⟨i,hi,ha⟩,⟨j,hj,hb⟩⟩ := ht _ hu
  have hx : z ∈ rows id (insert (s r) S) :=
    row_mem id (mem_insert_of_mem hu)
  have hy : s r ∈ rows id (insert (s r) S) := row_mem id (mem_insert_self ..)
  have ha' : i ∈ pool R F s := in_pool.mpr ⟨hi,by
    rw [ha]; exact fun h => hn (hf _ hx h)⟩
  have hb' : j ∈ pool R F s := in_pool.mpr ⟨hj,by
    rw [hb];exact fun h => he (sub_eq_zero.mp
      (hf _ ((rows id (insert (s r) S)).sub_mem hy hx) h)).symm⟩
  obtain ⟨a,hea⟩ := q.represented _ ha'
  obtain ⟨b,heb⟩ := q.represented _ hb'
  rw [ha] at hea
  refine ⟨a,mem_rim.mpr (.inr ⟨b,?_⟩),hea⟩
  rw [hea,heb,hb,q.anchor,←map_add,add_comm,sub_add_cancel]

end
end R65.Rate.Graph
