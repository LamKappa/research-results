import Word3.ProbePass
import Word3.ProbeExtra

/-! The all-cells streaming correction subtracts exactly Offers.extras
at every first-receiver address. -/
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

open Phys Offers
variable {ξ : Name p d} {z : I → Mark G k} {c : α} {e : Direct p d} {f : Hi I H A}

theorem tap_total (hb : Certified p b) (hp : 4 < p) (hc : c ∈ L.target)
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) ids z)
    (hv : Valid p τ ξ) (he : firstDirect τ (L.z c).1.1 ξ = e) (fa fb : α → ℤ) :
    (∑ s, tap b R g L fa fb s (c,e,f)) =
      ∑ a ∈ L.left, ∑ u ∈ L.right,
        if Term b ids R g L τ ξ e z c a u then fa a * fb u else 0 := by
  let s : Pass b I d := (τ,ids,tags z)
  rw [Fintype.sum_eq_single s]
  · exact local_exact b ids R g L τ hb hp hc h hv he fa fb
  · intro v hv'
    apply sum_eq_zero
    intro q _
    unfold amount
    apply ite_eq_right
    intro hs
    obtain ⟨ht,hi,hg,_⟩ := locate b v.2.1 R g v.2.2 L v.1 hb h hv he q hs
    exact hv' (Prod.ext ht (Prod.ext hi hg))

variable [Fintype Y]

theorem correction_eq (B : Serial p b) (hj : j ≤ ell p d)
    (hb : Certified p b) (hp : 4 < p) (hc : c ∈ L.target)
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) ids z)
    (hv : Valid p τ ξ) (he : firstDirect τ (L.z c).1.1 ξ = e) (fa fb : α → ℤ) :
    correction b R L fa fb hj (c,e,f) = denseExtras b ids R L τ B hj fa fb ξ e z c := by
  rw [dense_indexed b ids R L τ B hj fa fb ξ e z c (at_active p b ids h)]
  exact sum_congr rfl fun g _ => tap_total b ids R g L τ hb hp hc h hv he fa fb

variable [DecidableEq α]
   (r : Codec (Direct p d × Inter I G))
   (l : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) Y))
   (fa fb : α → ℤ)

def merged (B : Serial p b) (hj : j ≤ ell p d) (ξ : Name p d) (e : Direct p d)
    (z : I → Mark G k) (c : α) : ℤ :=
  batch (Post.active B)
    (Post.leftBank (mass L.left L.x fa e) (offsets b ids))
    (fun v u => Post.rightBank (rightTable L.right L.y fb e τ hj (back hj ξ) u)
      (offsets b ids) v)
    (shift R hj (back hj ξ)) (Post.heads p b z) (Post.slots B z)
    (Post.labels b z + shift R hj (back hj ξ) (front hj ξ)) (L.z c).2.2

theorem adjusted (B : Serial p b) (hj : j ≤ ell p d)
    (hb : Certified p b) (hp : 4 < p) (hc : c ∈ L.target)
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) ids z)
    (hv : Valid p τ ξ) (he : firstDirect τ (L.z c).1.1 ξ = e)
    (buf : Buffer α p d I H A)
    (seed : buf (c,e,f) = merged b ids R L τ fa fb B hj ξ e z c) :
    adjust b R L r l fa fb hj buf (c,e,f) =
      slot (mass L.left L.x fa e f)
        (mass L.right L.y fb ((L.z c).1.1-e) ((L.z c).1.2-f))
        (L.z c).2.1 (L.z c).2.2 := by
  rw [adjust_at,seed,correction_eq b ids R L τ B hj hb hp hc h hv he fa fb]
  have ht := Post.correct B z (at_active p b ids h) (offsets b ids)
    (mass L.left L.x fa e) (rightTable L.right L.y fb e τ hj (back hj ξ))
    (L.z c).2.2 (shift R hj (back hj ξ)) (front hj ξ)
  refine ht.trans ?_
  obtain ⟨hr,hf,hu⟩ := at_parts p b ids (x:=lock (L.z c)) h
  change slot (mass L.left L.x fa e (first (entries p b ids z)))
    (rightTable L.right L.y fb e τ hj (back hj ξ) (front hj ξ) (-Phys.snd (entries p b ids z)))
    (row (entries p b ids z)).2 _ = _
  have hright : right e (dig p τ ξ) = (L.z c).1.1 - e := by
    rw [right_iff hp,←he,firstDirect]
    abel
  rw [hf,hr,hu,neg_sub,rightTable,splice_parts,ite_eq_left hv,hright]
  rfl

end Word3.Probe
