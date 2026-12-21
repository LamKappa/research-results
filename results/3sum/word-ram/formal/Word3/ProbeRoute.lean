import Word3.ProbePacket

/-! A returned tuple identifies its receiving cell before the final tests.
For any fixed cell, these tests select exactly the packet of the dense
summand. Thus correction by one pass over returned tuples is legitimate. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I Y : Type} {k d j : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
  (L : Lanes α (Direct p d) (Hi I H A) (Band I T J) Y)
  (τ : Origin d)

open Phys

variable {ξ : Name p d} {z : I → Mark G k} {c : α} {e : Direct p d} {f : Hi I H A}

omit [Fintype I] [DecidableEq I] [DecidableEq Y] in
theorem locate (hb : Certified p b) {u : Origin d} {r : I → Fin b.batches}
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) r z)
    (hv : Valid p u ξ) (he : firstDirect u (L.z c).1.1 ξ = e)
    (q : Packet b.design R g t α) (hs : sent b ids R g t L τ c e f q) :
    τ = u ∧ ids = r ∧ t = tags z ∧ old b ids R g t L q = z ∧ name g q = ξ ∧ q.1.1.1 = c := by
  have hc : q.1.1.1 = c := congrArg Prod.fst hs.2
  have he' : firstDirect τ (L.z q.1.1.1).1.1 (name g q) = e := congrArg (fun y => y.2.1) hs.2
  have hf : (out b ids R g t L τ q).2.2 = f := congrArg (fun y => y.2.2) hs.2
  have ha : At p b (frame (L.z q.1.1.1).1.2 (L.z q.1.1.1).2.1
    (out b ids R g t L τ q).2.2) ids (old b ids R g t L q) := hs.1.2.1
  rw [hf,hc] at ha
  rw [hc] at he'
  have hd : dig p τ (name g q) = dig p u ξ := sub_right_injective (he'.trans he.symm)
  have ht := congrArg origin hd
  have hn := congrArg nameOf hd
  rw [origin_dig hs.1.1,origin_dig hv] at ht
  rw [nameOf_dig hs.1.1,nameOf_dig hv] at hn
  obtain ⟨hr,hz⟩ := at_unique p b ids _ r ha h hb
  exact ⟨ht,hr,(old_tag b ids R g t L q).symm.trans (congrArg tags hz),hz,hn,hc⟩

omit [Fintype I] [DecidableEq I] [DecidableEq Y] in
theorem unpack (hb : Certified p b)
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) ids z)
    (hv : Valid p τ ξ) (he : firstDirect τ (L.z c).1.1 ξ = e)
    (q : Packet b.design R g (tags z) α) (hs : sent b ids R g (tags z) L τ c e f q) :
    Term b ids R g L τ ξ e z c q.2.1 q.1.2 ∧
      q = packet b R g ξ z c q.2.1 q.1.2 := by
  obtain ⟨_,_,_,hz,hx,hc⟩ := locate b ids R g _ L τ hb h hv he q hs
  have ht : Term b ids R g L τ (name g q) (out b ids R g (tags z) L τ q).2.1
      (old b ids R g (tags z) L q) q.1.1.1 q.2.1 q.1.2 := hs.1.2.2.1
  rw [hs.2,hx,hz,hc] at ht
  have hu : q.2.2.2 = takeFree b R g (tags z) (advance b R g z) := by
    funext i j
    have hj := hs.1.2.2.2 i j
    change q.2.2.2 i j =
      (advance b R g (old b ids R g (tags z) L q) i).2 j.val.1 j.val.2 at hj
    rw [hz] at hj
    exact hj
  have hm : q.1.1.2 = still g ξ := by rw [←hx,name,combine_still]
  have hd : q.2.2.1 = bits g ξ := by rw [←hx,name,combine_bits]
  exact ⟨ht,Prod.ext (Prod.ext (Prod.ext hc hm) rfl) (Prod.ext rfl (Prod.ext hd hu))⟩

def amount (fa fb : α → ℤ) (c : α) (e : Direct p d) (f : Hi I H A)
    (q : Packet b.design R g t α) :=
  if sent b ids R g t L τ c e f q then fa q.2.1 * fb q.1.2 else 0

theorem local_exact (hb : Certified p b) (hp : 4 < p) (hc : c ∈ L.target)
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) ids z)
    (hv : Valid p τ ξ) (he : firstDirect τ (L.z c).1.1 ξ = e) (fa fb : α → ℤ) :
    (∑ q ∈ returned b ids R g (tags z) L τ, amount b ids R g (tags z) L τ fa fb c e f q) =
      ∑ a ∈ L.left, ∑ u ∈ L.right,
        if Term b ids R g L τ ξ e z c a u then fa a * fb u else 0 := by
  unfold amount
  rw [←sum_filter,←sum_product',←sum_filter]
  refine sum_bij' (fun q _ => (q.2.1,q.1.2))
    (fun x _ => packet b R g ξ z c x.1 x.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    obtain ⟨hr,hs⟩ := mem_filter.mp hq
    obtain ⟨hh,ha,_⟩ := (return_iff _ _ _ _ _).mp hr
    have hu := (hit_iff _ _ _ _ _).mp hh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hu.2.1⟩,(unpack b ids R g L τ hb h hv he q hs).1⟩
  · intro x hx
    obtain ⟨hp',ht⟩ := mem_filter.mp hx
    obtain ⟨ha,hu⟩ := mem_product.mp hp'
    exact mem_filter.mpr ⟨packet_return b ids R g L τ hp hc ha hu h he ht,
      packet_sent b ids R g L τ h hv he ht⟩
  · intro q hq
    exact (unpack b ids R g L τ hb h hv he q (mem_filter.mp hq).2).2.symm
  · intro x _
    rfl

end Word3.Probe
