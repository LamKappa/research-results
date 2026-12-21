import Word3.RankCollisionRam
import Word3.RankRawResult
import Word3.RankRelocate

/-!
Link the occurrence-level projection matrix to an arbitrary choice of one
representative per distinct source value. The descriptors and deduplication
maps are explicit preconditions and must be built by the caller.
-/

namespace Word3.Rank.Partition
open Word3.Ram Word3.Carry Word3.Grouped Raw ApplyRam FieldRam Finset
variable {p d n K b M : ℕ} [hp : Fact p.Prime] {x : Instance} {m : Store}
variable {L R : Side ℤ} {S : Shared} {q : Pattern d}

structure Positions (x : Instance) (L R : Side ℤ) : Prop where
  leftSet : L.items.toFinset = keys x.A
  rightSet : R.items.toFinset = keys x.B
  left : ∀ a ∈ L.items, ∃ i, x.A i = a ∧ L.pos a = i.val
  right : ∀ a ∈ R.items, ∃ i, x.B i = a ∧ R.pos a = x.a+i.val

theorem Positions.left_bound (h : Positions x L R) :
    ∀ a ∈ L.items, L.pos a < Raw.total x := by
  intro a ha
  obtain ⟨i,_,hi⟩ := h.left a ha
  rw [hi];unfold Raw.total;omega

theorem Positions.right_bound (h : Positions x L R) :
    ∀ a ∈ R.items, R.pos a < Raw.total x := by
  intro a ha
  obtain ⟨i,_,hi⟩ := h.right a ha
  rw [hi];unfold Raw.total;omega

theorem Positions.lengths (h : Positions x L R) :
    L.loc.len ≤ x.a ∧ R.loc.len ≤ x.b := by
  have ha := card_keys x.A
  have hb := card_keys x.B
  rw [← h.leftSet,List.toFinset_card_of_nodup L.unique,L.length] at ha
  rw [← h.rightSet,List.toFinset_card_of_nodup R.unique,R.length] at hb
  exact ⟨ha,hb⟩

theorem supplied_from_projection (offset : ℕ) (h : Positions x L R)
    (rows : PositionRows p b M K x q (Relocate.view offset m))
    (hbase : S.base = offset + output p (d+1) K (Raw.total x))
    (hstride : S.stride = Raw.total x)
    (hl : Resident m S 25 L) (hr : Resident m S 28 R) :
    supplied (signedData p x b M q) S L R K m := by
  refine ⟨hl,hr,?_⟩
  intro j hj
  constructor
  · intro a ha
    obtain ⟨i,rfl,hpos⟩ := h.left a ha
    rw [rowBase,hbase,hstride,hpos]
    simpa only [Relocate.view,Nat.add_assoc] using rows.left ⟨j,hj⟩ i
  · intro a ha
    obtain ⟨i,rfl,hpos⟩ := h.right a ha
    rw [rowBase,hbase,hstride,hpos]
    simpa only [Relocate.view,Nat.add_assoc] using rows.right ⟨j,hj⟩ i

theorem footprint {A : Type} (S : Shared) (L : Side A) (p : ℕ) :
    top S L p = S.tmp + (2*p+2)*L.loc.len := by
  unfold top endAt outBase
  ring

theorem collision_resources (S : Shared) (p : ℕ) {κ g : ℕ}
    (hx : Admissible x n κ g) (h : Positions x L R) :
    collisionTicks p L.loc.len R.loc.len ≤ (54*p+451)*(2*n)+618 ∧
    max (top S L p) (top S R p) ≤ S.tmp+(2*p+2)*n := by
  have ha := h.lengths.1.trans hx.lengthA
  have hb := h.lengths.2.trans hx.lengthB
  rw [collision_ticks,footprint,footprint]
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _,
    max_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _)⟩

theorem prepend_pack {h : ℕ} (H : Dig p d →ₗ[ZMod p] Dig p h) (r : Row p d)
    (v : Dig p d) :
    Packed.pack (Plan.prepend H r v) = (r v).val * p^h + Packed.pack (H v) := by
  let i : Fin p := ⟨(r v).val,ZMod.val_lt _⟩
  have he : (i.val : ZMod p) = r v := ZMod.natCast_zmod_val _
  change Packed.pack (Fin.cons (r v) (H v) : Dig p (h+1)) = _
  simpa only [he] using Packed.pack_cons i (H v)

end Word3.Rank.Partition
