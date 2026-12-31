import RP.SF167.CoverTable

namespace R67.Price
noncomputable section
variable {s t f a₁ a₂ b₁ b₂ y : ℚ}

theorem combine_bound (h : 0 ≤ t) (ht : t ≤ 1) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    mix t a₁ a₂ ≤ mix t b₁ b₂ := add_le_add (mul_le_mul_of_nonneg_left h₁ h)
      (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht))
theorem combine_upper (h : 0 ≤ t) (ht : t ≤ 1) (h₁ : a₁ ≤ y) (h₂ : a₂ ≤ y) :
    mix t a₁ a₂ ≤ y := (combine_bound h ht h₁ h₂).trans_eq (by unfold mix;ring)
theorem combine_equality (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    mix t a₁ a₂ = mix t b₁ b₂ := by rw [h₁,h₂]

variable {P : Plan} {k : Role}
set_option maxHeartbeats 800000 in
theorem Permits.shape (h : Permits k P) : P.shape k := by
  induction h with
  | atom hp => exact vertices_ok k _ hp
  | @blend P S t hp hs hl hu ih is =>
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17⟩ := ih
    obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17⟩ := is
    unfold Plan.shape
    simp only [combine,mix]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have hx := combine_bound hl hu p0 q0
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p1 q1
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p2 q2
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p3 q3
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p4 q4
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p5 q5
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p6 q6
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p7 q7
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p8 q8
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p9 q9
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p10 q10
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p11 q11
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p12 q12
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p13 q13
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p14 q14
      unfold mix at hx
      linarith only [hx]
    · have hx := combine_bound hl hu p15 q15
      unfold mix at hx
      linarith only [hx]
    · intro hk
      have hx := combine_bound hl hu (p16 hk).1 (q16 hk).1
      unfold mix at hx
      exact ⟨by linarith only [hx],by rw [(p16 hk).2,(q16 hk).2]; ring⟩
    · intro hk
      rw [(p17 hk).1,(q17 hk).1,(p17 hk).2,(q17 hk).2]
      constructor <;> ring

theorem Permits.maximal (h : Permits k P) (F : Plan → ℚ)
    (aff : ∀ x B D, F (combine x B D) = mix x (F B) (F D))
    (hv : ∀ U ∈ vertices k, F U ≤ y) : F P ≤ y := by
  induction h with
  | atom hu => exact hv _ hu
  | blend _ _ hl hu ih is =>
    rw [aff]
    exact combine_upper hl hu ih is

def dominated (W : Box) (E : Envelope) :=
  ∀ (k : Role) (P : Plan), Permits k P → tested W E k P

theorem all_vertices {W : Box} {E : Envelope} (hv : stored W E = true)
    (t : Role) {P} (hp : P ∈ vertices t) : tested W E t P := by
  have ht : t ∈ [Role.ordinary,.anchored,.extra] := by cases t <;> simp
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hv _ ht) _ hp)

theorem due_affine (s f q : ℚ) (k : Kind) (b : Bool) (x : ℚ) (P S : Plan) :
    due s f q k b (combine x P S) = mix x (due s f q k b P) (due s f q k b S) := by
  unfold due
  cases b <;> simp [combine,mix] <;> ring

theorem full_check {W : Box} {P : Plan} {f : ℚ} {D : Four} (hp : Permits k P)
    (h : ∀ U ∈ vertices k, probes W f U D) : probes W f P D := by
  have hh (q z : ℚ) (hq : ∀ U ∈ vertices k, duo W f q U z) :
      duo W f q P z :=
    ⟨hp.maximal _ (due_affine _ _ _ _ _) (fun U hu => (hq U hu).1),
      hp.maximal _ (due_affine _ _ _ _ _) (fun U hu => (hq U hu).2)⟩
  exact ⟨hh _ _ (fun _ hx => (h _ hx).1), hh _ _ (fun _ hx => (h _ hx).2.1),
    hh _ _ (fun _ hx => (h _ hx).2.2.1), hh _ _ (fun _ hx => (h _ hx).2.2.2)⟩

theorem dominates {W : Box} {E : Envelope} (hv : stored W E = true) : dominated W E := by
  intro t P hp
  have he := fun U hu => all_vertices hv t (P:=U) hu
  have hl := fun U hu => (he U hu).1
  constructor
  · have ha (q x : ℚ) (U D : Plan) :
        finalLoss W.high q W.kind.preferred (combine x U D) =
          mix x (finalLoss W.high q W.kind.preferred U) (finalLoss W.high q W.kind.preferred D) := by
      unfold finalLoss
      split <;> simp only [combine,mix] <;> ring
    exact ⟨hp.maximal (earlyLoss W.high) (by intros;simp only [earlyLoss,combine,mix];ring)
              (fun _ hi => (hl _ hi).1),
      hp.maximal _ (ha _) (fun _ hi => (hl _ hi).2.1),
      hp.maximal _ (ha _) (fun _ hi => (hl _ hi).2.2.1),
      hp.maximal _ (ha _) (fun _ hi => (hl _ hi).2.2.2)⟩
  · split
    next ht =>
      have hn (U : Plan) (hu : U ∈ vertices t) := (he U hu).2
      simp only [ite_eq_left ht] at hn
      have ha (j x : ℚ) (U D : Plan) :
          ordinaryDue W.high W.f1 j (combine x U D) =
            mix x (ordinaryDue W.high W.f1 j U) (ordinaryDue W.high W.f1 j D) := by
        simp only [ordinaryDue,combine,mix]; ring
      exact ⟨hp.maximal _ (ha _) (fun _ hi => (hn _ hi).1),
        hp.maximal _ (ha _) (fun _ hi => (hn _ hi).2)⟩
    next ht =>
      have hn (U : Plan) (hu : U ∈ vertices t) := (he U hu).2
      simp only [ite_eq_right ht] at hn
      exact ⟨full_check hp (fun _ hi => (hn _ hi).1),full_check hp (fun _ hi => (hn _ hi).2)⟩
end
end R67.Price
