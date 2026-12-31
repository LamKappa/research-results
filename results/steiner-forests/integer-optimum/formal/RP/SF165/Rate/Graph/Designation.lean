import RP.SF165.Rate.Graph.Single
import RP.SF165.Rate.Graph.Freedom

/-! Membership of a wall in the designated span requires an actual
generator from one end of that very wall. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E M I : Type} [AddCommGroup M] [Module Bit M] [DecidableEq X]
  [DecidableEq E] [Fintype E] {G : Ends X E} {v : E → M}
  {h i j : E} {S : Finset X} {B : Finset I} {f : I → M}

theorem Code.relatives (c : Code G v) (hs : Shore G h S)
    (hi : i ∈ wall G h S) (hj : j ∈ wall G h S) : i=j ∨ v i+v j=v h := by
  obtain ⟨k,_,hk,he⟩ := c.wall_partner hs hi
  rw [hk,mem_insert,mem_singleton] at hj
  exact hj.elim (fun ht => .inl ht.symm) (fun ht => .inr (ht.symm ▸ he))

theorem Code.hit_generator (c : Code G v)
    (hg : ∀ z ∈ B,∃ e ∈ rim v h,v e=f z)
    (hs : Shore G h S) (hi : i ∈ wall G h S)
    (hm : v i ∈ rows f B) :
    ∃ z ∈ B,∃ e ∈ wall G h S,v e=f z := by
  obtain ⟨d,hd⟩ := c.detect hs
  have hv : d (v i)=1 :=
    (hd _ (mem_rim.mpr (.inr (c.wall_iff.mpr ⟨S,hs,hi⟩)))).trans (ite_eq_left hi)
  by_contra! hn
  have hle : rows f B ≤ d.ker := by
    apply rows_le.mpr
    intro z hz
    obtain ⟨e,he,eq⟩ := hg _ hz
    rw [←eq,LinearMap.mem_ker,hd e he,flag,ite_eq_right]
    exact fun ht => hn z hz e ht eq
  exact one_ne_zero (hv.symm.trans (hle hm))

theorem Code.designated (c : Code G v) (hh : v h ∈ rows f B)
    (hg : ∀ z ∈ B,∃ e ∈ rim v h,v e=f z)
    (hi : Buddy v h i) :
    v i ∈ rows f B ↔ ∃ z ∈ B,f z=v i ∨ v i+f z=v h := by
  constructor
  · intro hm
    obtain ⟨S,hs,hs'⟩ := c.wall_iff.mp hi
    obtain ⟨z,hz,e,he,eq⟩ := c.hit_generator hg hs hs' hm
    refine ⟨z,hz,?_⟩
    rw [←eq]
    rcases c.relatives hs hs' he with hu|hu
    · exact .inl (congrArg v hu.symm)
    exact .inr hu
  rintro ⟨z,hz,he|he⟩
  · exact he ▸ row_mem f hz
  have ht := (rows f B).add_mem hh (row_mem f hz)
  rwa [← he,add_assoc,bits_add,add_zero] at ht

section Physical
variable {D J : Type} [DecidableEq D] {F A : Finset J} {s : J → Mask D}
  {R : Finset D} {r : J} {Y : Ends X ↥A} {k t i' : ↥A} {L : Finset (Mask D)}

theorem View.designated (q : View F s R r A Y k)
    (hb : Base (labels R s A) R k L)
    (hi : Buddy (labels R s A) k t) :
    labels R s A t ∈ baseSpace R L ↔ ∃ z ∈ L,clip R z=labels R s A t ∨
      labels R s A t+clip R z=labels R s A k :=
  q.code.designated hb.root hb.named hi

theorem View.present (q : View F s R r A Y k)
    (hb : Base (labels R s A) R k L)
    (he : labels R s A t+labels R s A i'=labels R s A k)
    (ht : labels R s A t ∈ baseSpace R L) :
    ∃ z ∈ L,clip R z=labels R s A t ∨ clip R z=labels R s A i' := by
  obtain ⟨z,hz,ht'⟩ := (q.designated hb ⟨_,he⟩).mp ht
  exact ⟨z,hz,ht'.imp_right (fun h => add_left_cancel (h.trans he.symm))⟩

end Physical
end
end R65.Rate.Graph
