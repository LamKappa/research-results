import Word3.ProbeTerms

/-!
Every dense summand produces one sparse return. No equality of signed
weight sums is used to infer support.
-/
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

abbrev Packet (D : Design G k) (R : Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
    (α : Type) := Returned α (FreeStrings D R g t) g

def packet (ξ : Name p d) (z : I → Mark G k) (c a u : α) :
    Packet b.design R g (tags z) α :=
  (((c,still g ξ),u),(a,bits g ξ,takeFree b R g (tags z) (advance b R g z)))

def old (h : Packet b.design R g t α) : I → Mark G k :=
  previous p b ids R g t (lock (L.z h.1.1.1)) (L.y h.1.2).1.2 h.2.2.2

def out (h : Packet b.design R g t α) : α × Direct p d × Hi I H A :=
  let c := h.1.1.1
  (c,firstDirect τ (L.z c).1.1 (name g h),
    (L.z c).1.2 + Phys.snd (entries p b ids (old b ids R g t L h)))

def verify (h : Packet b.design R g t α) : Prop :=
  let c := h.1.1.1
  let z := old b ids R g t L h
  let e := out b ids R g t L τ h
  let ξ := name g h
  Valid p τ ξ ∧
  At p b (frame (L.z c).1.2 (L.z c).2.1 e.2.2) ids z ∧
  Term b ids R g L τ ξ e.2.1 z c h.2.1 h.1.2 ∧
  ∀ i q, h.2.2.2 i q = (advance b R g z i).2 q.val.1 q.val.2

def sent (c : α) (e : Direct p d) (f : Hi I H A) (h : Packet b.design R g t α) : Prop :=
  verify b ids R g t L τ h ∧ out b ids R g t L τ h = (c,e,f)

def returned := returns L (adapter p b ids R g t) τ g

variable {e : Direct p d} {f : Hi I H A} {c a u : α} {ξ : Name p d} {z : I → Mark G k}

omit [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y] [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] in
theorem old_tag (h : Packet b.design R g t α) : tags (old b ids R g t L h) = t := rfl

omit [Fintype T] [Fintype I] [DecidableEq I] [DecidableEq Y] in
theorem packet_old
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) ids z)
    (hterm : Term b ids R g L τ ξ e z c a u) :
    old b ids R g (tags z) L (packet b R g ξ z c a u) = z := by
  obtain ⟨_,hv,_,hy,_⟩ := hterm
  have hr : row (entries p b ids z) = lock (L.z c) := (at_parts p b ids (x:=lock (L.z c)) h).1
  have hd := previous_real p b ids R g z (at_active p b ids h) hv
  rw [hr,← show (L.y u).1.2 = -Phys.snd (entries p b ids (advance b R g z)) from
      congrArg Prod.snd hy] at hd
  exact hd

omit [Fintype T] [Fintype I] [DecidableEq I] [DecidableEq Y] in
theorem packet_out
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) ids z)
    (he : firstDirect τ (L.z c).1.1 ξ = e)
    (hterm : Term b ids R g L τ ξ e z c a u) :
    out b ids R g (tags z) L τ (packet b R g ξ z c a u) = (c,e,f) := by
  have hf : Phys.snd (entries p b ids z) = f-(L.z c).1.2 :=
    (at_parts p b ids (x:=lock (L.z c)) h).2.2
  unfold out
  rw [packet_old b ids R g L τ h hterm,hf]
  simp only [packet,name,combine_of,he,add_sub_cancel]

omit [Fintype T] [Fintype I] [DecidableEq I] [DecidableEq Y] in
theorem packet_sent
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) ids z)
    (hv : Valid p τ ξ) (he : firstDirect τ (L.z c).1.1 ξ = e)
    (ht : Term b ids R g L τ ξ e z c a u) :
    sent b ids R g (tags z) L τ c e f (packet b R g ξ z c a u) := by
  have ho := packet_out b ids R g L τ h he ht
  refine ⟨?_,ho⟩
  unfold verify
  dsimp only
  rw [ho,packet_old b ids R g L τ h ht]
  simp only [packet,name,combine_of]
  exact ⟨hv,h,ht,fun _ _ => rfl⟩

omit [Fintype T] in
theorem packet_return (hp : 4 < p) (hc : c ∈ L.target) (ha : a ∈ L.left) (hu : u ∈ L.right)
    (h : At p b (frame (L.z c).1.2 (L.z c).2.1 f) ids z)
    (he : firstDirect τ (L.z c).1.1 ξ = e)
    (ht : Term b ids R g L τ ξ e z c a u) :
    packet b R g ξ z c a u ∈ returned b ids R g (tags z) L τ := by
  obtain ⟨_,hn,hx,hy,hd,hY⟩ := ht
  have hz := at_active p b ids h
  have hr : row (entries p b ids z) = lock (L.z c) := (at_parts p b ids (x:=lock (L.z c)) h).1
  have hsrc : (L.y u).1.2 = -Phys.snd (entries p b ids (advance b R g z)) := congrArg Prod.snd hy
  have hh := real_fit p b ids R g z hz hn
  rw [hr,←hsrc] at hh
  let V := takeFree b R g (tags z) (advance b R g z)
  have hval := result_real p b ids R g z hz hn
  rw [hr,←hsrc,result_eq p b ids R g _ hh] at hval
  unfold returned
  rw [return_iff]
  refine ⟨(hit_iff _ _ _ _ _).mpr ⟨hc,hu,?_,(adapter_fits _ _ _ _ _ _ _ _).mpr hh⟩,ha,?_⟩
  · change (L.y u).1.1 = wanted τ g (L.z c).1.1 (still g ξ)
    rw [wanted_eq hp,he]
    exact congrArg Prod.fst hy
  · let B := adapter p b ids R g (tags z)
    have hhi : (B.fixed (lock (L.z c)) (L.y u).1.2).1 + (B.extra V).1 =
        first (entries p b ids (advance b R g z)) := congrArg Prod.fst hval
    have hlo : (B.fixed (lock (L.z c)) (L.y u).1.2).2 + (B.extra V).2 =
        (row (entries p b ids (advance b R g z))).2 := congrArg Prod.snd hval
    apply Prod.ext <;> apply Prod.ext
    · change (L.x a).1.1 =
        firstDirect τ (L.z c).1.1 (fixedBits g (still g ξ)) + -digitRaw p (freeBits g (bits g ξ))
      have hm := digit_split (p:=p) (d:=d) g (still g ξ) (bits g ξ)
      rw [combine_of] at hm
      rw [show (L.x a).1.1 = e from congrArg Prod.fst hx,←he]
      unfold firstDirect dig
      rw [hm]
      abel
    · exact (congrArg Prod.snd hx).trans hhi.symm
    · change (L.x a).2.1 = (B.fixed (lock (L.z c)) (L.y u).1.2).2 - (L.y u).2.1 + (B.extra V).2
      rw [sub_add_eq_add_sub,hlo]
      exact eq_sub_iff_add_eq.mpr hd
    · change (L.x a).2.2 = (L.z c).2.2 - (L.y u).2.2 + 0
      rw [add_zero]
      exact eq_sub_iff_add_eq.mpr hY

end Word3.Probe
