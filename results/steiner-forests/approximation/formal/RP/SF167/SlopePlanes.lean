import RP.SF167.ConvexPlans

namespace R67.Price
noncomputable section
variable {u v x y l h t : ℚ}
theorem within (hl : l ≤ x) (hh : x ≤ h) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ x = mix t l h := by
  rcases eq_or_lt_of_le (hl.trans hh) with he|he
  · exact ⟨0, le_rfl,zero_le_one,by unfold mix;linarith⟩
  have hp := sub_pos.mpr he
  refine ⟨(h-x)/(h-l), div_nonneg (sub_nonneg.mpr hh) hp.le,
    (div_le_one hp).mpr (by linarith),?_⟩
  unfold mix
  field_simp
  ring

theorem two_ends {F : ℚ → ℚ} (hl : l ≤ x) (hh : x ≤ h)
    (aff : ∀ t l h, F (mix t l h) = mix t (F l) (F h))
    (h₀ : F l ≤ 0) (h₁ : F h ≤ 0) : F x ≤ 0 := by
  obtain ⟨t,ht,hu,rfl⟩ := within hl hh
  rw [aff]
  exact combine_upper ht hu h₀ h₁

inductive Piece | first | middle | last
def Piece.lo (f : ℚ) : Piece → ℚ
  | .first => 0
  | .middle => f
  | .last => (1+f)/2
def Piece.hi (f : ℚ) : Piece → ℚ
  | .first => f
  | .middle => (1+f)/2
  | .last => 1

theorem segment (f q : ℚ) (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    ∃ i : Piece, i.lo f ≤ q ∧ q ≤ i.hi f := by
  rcases le_total q f with h | h
  · exact ⟨.first,h₀,h⟩
  rcases le_total q ((1+f)/2) with e | e
  · exact ⟨.middle,h,e⟩
  exact ⟨.last,e,h₁⟩

theorem Piece.valid (i : Piece) {f : ℚ} (hl : 0 ≤ f) (hh : f ≤ 1) :
    i.lo f ≤ i.hi f := by cases i <;> simp only [lo,hi] <;> linarith

def Piece.loss (f q : ℚ) : Piece → ℚ
  | .first => 0
  | .middle => 0
  | .last => (2*q-1-f)/2
def Piece.need (f q : ℚ) : Piece → ℚ
  | .first => 2*q-f
  | .middle => f
  | .last => f

theorem Piece.identities (i : Piece) {f q : ℚ} (hu : f ≤ 1)
    (hl : i.lo f ≤ q) (hh : q ≤ i.hi f) :
    hinge f q = i.loss f q ∧ 2*min q f - f = i.need f q := by
  unfold hinge
  cases i <;> simp only [lo,hi,loss,need] at *
  · rw [max_eq_left (by linarith),min_eq_left hh]
    simp
  · rw [max_eq_left (by linarith),min_eq_right hl]
    constructor <;> ring
  rw [max_eq_right (by linarith),min_eq_right (by linarith)]
  constructor <;> ring

def plane (s h u : ℚ) (k : Kind) (extra : Bool) (P : Plan) (i : Piece) (f q : ℚ) :=
  a*(1+f)/4+P.c/2 + (s-1-q)*P.x + (s-1/2-i.loss f q)*(P.y-P.z) +
  (if extra then s*P.z+P.U*(if k == .capOrd then 1 else i.need f q) else 0) -
  shareAt h u q

theorem identity_at {f q s h u : ℚ} {k : Kind} {extra : Bool} {P : Plan} {i : Piece}
    (hu : f ≤ 1) (hl : i.lo f ≤ q) (hh : q ≤ i.hi f) :
    plane s h u k extra P i f q = due s f q k extra P - shareAt h u q := by
  unfold plane due affected
  obtain ⟨h₁,h₂⟩ := i.identities hu hl hh
  rw [h₁,h₂]

set_option maxHeartbeats 1000000 in
theorem plane_affine (s h u : ℚ) (k : Kind) (e : Bool) (P : Plan) (i : Piece)
    (t f g q v : ℚ) :
    plane s h u k e P i (mix t f g) (mix t q v) =
    mix t (plane s h u k e P i f q) (plane s h u k e P i g v) := by
  unfold plane
  cases i <;> simp only [Piece.loss,Piece.need,mix,shareAt] <;> split_ifs <;> ring

def endpoint (s f h u : ℚ) (k : Kind) (e : Bool) (P : Plan) :=
    due s f 0 k e P ≤ shareAt h u 0 ∧ due s f f k e P ≤ shareAt h u f ∧
    due s f ((1+f)/2) k e P ≤ shareAt h u ((1+f)/2) ∧ due s f 1 k e P ≤ shareAt h u 1

theorem end_bound {s f h u : ℚ} {k : Kind} {e : Bool} {P : Plan} (i : Piece)
    (h₀ : 0 ≤ f) (h₁ : f ≤ 1) (hh : endpoint s f h u k e P) :
    plane s h u k e P i f (i.lo f) ≤ 0 ∧ plane s h u k e P i f (i.hi f) ≤ 0 := by
  have hv := i.valid h₀ h₁
  rw [identity_at h₁ le_rfl hv,identity_at h₁ hv le_rfl]
  simp only [sub_nonpos]
  cases i with
  | first => exact ⟨hh.1,hh.2.1⟩
  | middle => exact ⟨hh.2.1,hh.2.2.1⟩
  | last => exact hh.2.2

theorem between_corners {s f h u x y q : ℚ} {k : Kind} {e : Bool} {P : Plan}
    (hx : 0 ≤ x) (hy : y ≤ 1) (hf : x ≤ f) (hf' : f ≤ y) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (he : endpoint s x h u k e P) (he' : endpoint s y h u k e P) :
    due s f q k e P ≤ shareAt h u q := by
  obtain ⟨i,hl,hh⟩ := segment f q hq hq'
  obtain ⟨l₀,h₀⟩ := end_bound i hx (hf.trans (hf'.trans hy)) he
  obtain ⟨l₁,h₁⟩ := end_bound i (hx.trans (hf.trans hf')) hy he'
  rw [←sub_nonpos,←identity_at (hf'.trans hy) hl hh]
  have h₁' : plane s h u k e P i f (i.lo f) ≤ 0 := by
    apply two_ends (F:=fun z => plane s h u k e P i z (i.lo z)) hf hf' _ l₀ l₁
    intro t a b
    rw [show i.lo (mix t a b) = mix t (i.lo a) (i.lo b)
      by cases i <;> simp only [Piece.lo,mix] <;> ring]
    exact plane_affine ..
  have h₂' : plane s h u k e P i f (i.hi f) ≤ 0 := by
    apply two_ends (F:=fun z => plane s h u k e P i z (i.hi z)) hf hf' _ h₀ h₁
    intro t a b
    rw [show i.hi (mix t a b) = mix t (i.hi a) (i.hi b)
      by cases i <;> simp only [Piece.hi,mix] <;> ring]
    exact plane_affine ..
  apply two_ends (F:=plane s h u k e P i f) hl hh _ h₁' h₂'
  intro t a b
  have he₀ := plane_affine s h u k e P i t f f a b
  rw [show mix t f f = f by unfold mix;ring] at he₀
  exact he₀

end
end R67.Price
