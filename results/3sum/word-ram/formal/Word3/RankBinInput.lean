import Word3.RankRetain
import Word3.RankBucketInterface

/-! Tie the B-evaluator input to the original tape, including the target
positions. All three digit spans and all three projected spans use the
same ordinal of the occurrence, even for repeated input values. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam BatchRam Raw Carry Partition ApplyRam FieldRam Grouped
variable {p d n h b M κ K j base t : ℕ} [hp : Fact p.Prime] {x : Instance} {m : Store}
variable {S : Shared} {L R C : Side ℤ}

structure Positions (x : Instance) (L R C : Side ℤ) : Prop extends Partition.Positions x L R where
  targetSet : C.items.toFinset = keys x.C
  target : ∀ a ∈ C.items, ∃ i, x.C i = a ∧ C.pos a = x.a+x.b+i.val

theorem Positions.target_bound (h : Positions x L R C) :
    ∀ a ∈ C.items, C.pos a < Raw.total x := by
  intro a ha
  obtain ⟨i,_,hi⟩ := h.target a ha
  rw [hi]; unfold Raw.total;omega

theorem positions_ready (q : Pattern d) (offset : ℕ) (h : Positions x L R C)
    (rows : PositionRows p b M K x q (Relocate.view offset m))
    (digits : MatrixData (Relocate.view offset m) (source p (d+1) K)
      (allVectors p b M x q))
    (hbase : S.base = offset+output p (d+1) K (Raw.total x))
    (hstride : S.stride = Raw.total x)
    (hl : Resident m S 25 L) (hr : Resident m S 28 R) (hc : Resident m S 31 C)
    (h45 : m 45 = ↑(d+1)) (h49 : m 49 = ↑(offset+source p (d+1) K)) (hj : j < height p (d+1) K) :
    Ready m (signedData p x b M q) S L R C (menu p (d+1) K (atRow p (d+1) K j))
      (offset+source p (d+1) K) j := by
  have ha := supplied_from_projection offset h.toPositions rows hbase hstride hl hr
  refine ⟨⟨hl,h45,h49,?_,(ha.2.2 j hj).1⟩,
    ⟨hr,h45,h49,?_,(ha.2.2 j hj).2⟩,⟨hc,h45,h49,?_,?_⟩⟩
  · intro a hmem l
    obtain ⟨i,rfl,hpos⟩ := h.left a hmem
    rw [hpos]
    simpa only [Relocate.view,allVectors,Fin.append_left,Fin.val_castAdd,
      Function.comp_apply,Nat.add_assoc] using digits (Fin.castAdd x.c (Fin.castAdd x.b i)) l
  · intro a hmem l
    obtain ⟨i,rfl,hpos⟩ := h.right a hmem
    rw [hpos]
    simpa only [Relocate.view,allVectors,Fin.append_left,Fin.append_right,
      Fin.val_castAdd,Fin.val_natAdd,Function.comp_apply,Nat.add_assoc] using
        digits (Fin.castAdd x.c (Fin.natAdd x.a i)) l
  · intro a hmem l
    obtain ⟨i,rfl,hpos⟩ := h.target a hmem
    rw [hpos]
    simpa only [Relocate.view,allVectors,Fin.append_right,Fin.val_natAdd,
      Function.comp_apply,Nat.add_assoc] using digits (Fin.natAdd (x.a+x.b) i) l
  intro a hmem
  obtain ⟨i,rfl,hpos⟩ := h.target a hmem
  rw [rowBase,hbase,hstride,hpos]
  simpa only [Relocate.view,Nat.add_assoc] using rows.target ⟨j,hj⟩ i

theorem from_execution (hx : Admissible x n κ h) (q : Pattern d)
    (hb : 2 ≤ b) (hprime : 4*b < p) (hc : Count b (4*n^κ) d) {start : Store}
    (hm : start 0 = ↑(bits q))
    {s w : ℕ} (hr : Run (x.tape n) (inputWords n) s w (fullCode p b κ K) start m t) :
    MatrixData m (source p (d+1) K) (allVectors p b (n^κ) x q) ∧
    PositionRows p b (n^κ) K x q m := by
  obtain ⟨out,u,run,_,_,_,_,_,_,rows,_⟩ := project_with_count p K hx hb hprime hc q hm
  exact ⟨resident_digits hx q hb hprime hc hm hr,by rw [(hr.unique run).1];exact rows⟩

end Word3.Rank.BinData
