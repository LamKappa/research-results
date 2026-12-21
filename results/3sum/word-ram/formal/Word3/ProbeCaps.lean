import Word3.ProbeWork

/-!
Fibre bounds on actual indexed records. At this stage no tail coordinates
and no signs of weights are used to limit a high-prefix bucket.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Probe
open Orbit Finset
open scoped Classical

variable {α S F D U K Y : Type}

theorem by_key {P Q : Type} [DecidableEq Q] (V : Finset P) (f : P → Q) (R : Finset Q)
    (h : ∀ v ∈ V, f v ∈ R) (B : ℕ) (hb : ∀ x ∈ R, (V.filter (fun v => f v = x)).card ≤ B) :
    V.card ≤ R.card * B := by
  rw [card_eq_sum_card_fiberwise (s:=V) (t:=R) (f:=f) h]
  exact (sum_le_card_nsmul _ _ B hb).trans_eq (smul_eq_mul _ _)

def Caps [DecidableEq S] [DecidableEq F] [DecidableEq D] (V : Finset α) (f : α → Entry S F D Y)
    (B : ℕ) : Prop :=
  ∀ h : S × F × D, (V.filter fun a => ((f a).1.1,(f a).1.2,(f a).2.1) = h).card ≤ B

def admissible [Fintype F] [Fintype D] [DecidableEq K] (A : Adapter F D U K) :=
  (univ : Finset ((F × D) × F)).filter fun x => A.offer x.2 = A.ask x.1

variable {p d : ℕ} [Fact p.Prime] [DecidableEq K] [DecidableEq F] [DecidableEq D]
  (L : Lanes α (Direct p d) F D Y) (A : Adapter F D U K)
  (τ : Origin d) (g : Name p d) {B : ℕ}

def hitCode (q : Query α g) :=
  let c := L.z q.1.1
  let b := L.y q.2
  ((c.1.1,q.1.2),((lock c,b.1.2),b.2.1))

theorem hit_count [Fintype F] [Fintype D]
    (hy : Caps L.right L.y B) (hz : Caps L.target L.z B) :
    (hits L A τ g).card ≤
      Fintype.card (Direct p d) * 2^(ell p d-Shifts.weight g) *
        ((admissible A).card * Fintype.card D) * (B*B) := by
  let R := ((univ : Finset (Direct p d × Static g)) ×ˢ
    (admissible A ×ˢ (univ : Finset D)))
  have hn : R.card = Fintype.card (Direct p d) * 2^(ell p d-Shifts.weight g) *
        ((admissible A).card * Fintype.card D) := by
    simp only [R,card_product,card_univ,Fintype.card_prod,static_count]
  rw [←hn]
  apply by_key _ (hitCode L g) R
  · intro q hq
    have h := (hit_iff L A τ g q).mp hq
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h.2.2.2⟩,mem_univ _⟩⟩
  · rintro ⟨⟨r,m⟩,⟨⟨u,v⟩,w⟩,d'⟩ _
    refine le_trans ?_ (Nat.mul_le_mul (hz (r,u,v)) (hy (wanted τ g r m,w,d')))
    rw [←card_product]
    apply card_le_card_of_injOn (fun q : Query α g => (q.1.1,q.2))
    · intro q hq
      obtain ⟨h1,h2⟩ := mem_filter.mp hq
      obtain ⟨hc,hb,hs,_⟩ := (hit_iff L A τ g q).mp h1
      simp only [hitCode,lock,Prod.mk.injEq] at h2
      obtain ⟨⟨he,hm⟩,⟨⟨hu,hv⟩,hw⟩,hd⟩ := h2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hc,Prod.ext he (Prod.ext hu hv)⟩,
        mem_filter.mpr ⟨hb,Prod.ext (by rw [hs,he,hm]) (Prod.ext hw hd)⟩⟩
    · intro a ha b hb he
      have hm := congrArg (fun q => q.1.2)
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      exact Prod.ext (Prod.ext (Prod.mk.inj he).1 hm) (Prod.mk.inj he).2

variable [Fintype U] [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y] [DecidableEq Y]

theorem return_count (hx : Caps L.left L.x B) :
    (returns L A τ g).card ≤ (hits L A τ g).card * (2^Shifts.weight g * Fintype.card U) * B := by
  let R := hits L A τ g ×ˢ (univ : Finset (Toggle g × U))
  have hn : R.card = (hits L A τ g).card * (2^Shifts.weight g * Fintype.card U) := by
    simp only [R,card_product,card_univ,Fintype.card_prod,toggle_count]
  rw [←hn]
  apply by_key _ (fun h : Returned α U g => (h.1,h.2.2)) R
  · intro h hh
    exact mem_product.mpr ⟨((return_iff L A τ g h).mp hh).1,mem_univ _⟩
  · rintro ⟨q,u⟩ _
    refine le_trans ?_ (hx (high (known L A τ g q + translation A g u)))
    apply card_le_card_of_injOn (fun h : Returned α U g => h.2.1)
    · intro h hh
      obtain ⟨hm,he⟩ := mem_filter.mp hh
      obtain ⟨_,ha,hk⟩ := (return_iff L A τ g h).mp hm
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      rw [h1,h2] at hk
      exact mem_filter.mpr ⟨ha,congrArg high hk⟩
    · intro a ha b hb he
      obtain ⟨hq,hu⟩ := Prod.mk.inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      exact Prod.ext hq (Prod.ext he hu)

theorem batch_return_count [Fintype F] [Fintype D]
    (hx : Caps L.left L.x B) (hy : Caps L.right L.y B) (hz : Caps L.target L.z B) :
    (returns L A τ g).card ≤ Fintype.card (Direct p d) * 2^ell p d *
      ((admissible A).card * Fintype.card U) * Fintype.card D * B^3 := by
  refine (return_count L A τ g hx).trans ((Nat.mul_le_mul_right B
    (Nat.mul_le_mul_right _ (hit_count L A τ g hy hz))).trans_eq ?_)
  have he : 2^ell p d = 2^(ell p d-Shifts.weight g) * 2^Shifts.weight g := by
    rw [←pow_add,Nat.sub_add_cancel (Shifts.weight_le _)]
  rw [he]
  ring

end Word3.Probe
