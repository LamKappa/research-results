import BOne.TailScores

/-! Recode only the tail alphabet by an injective additive map.
The population and every physical identity are kept unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option synthInstance.maxSize 12288
namespace BOne.Screen
open Finset
variable {T I G H E U C K : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [Fintype T] [Fintype E]
  [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup C] [AddCommGroup K]
  {L : Layout T I G} {s : ℕ}
  (B : Block L H E U) (A : Finset (Fin s → G))
  (D : Input H E U C s) (P : Paint H E U C s)

theorem recode (φ : C →+ K) (h : Function.Injective φ) :
    hits B A (projection D φ) (restrictTail P φ) = hits B A D P := by
  have l (x : SiteS H E s) :
      (projection D φ).left (restrictTail P φ) x = φ (D.left P x) := (map_add φ _ _).symm
  have r (x : SiteS H E s) :
      (projection D φ).right (restrictTail P φ) x = φ (D.right P x) := (map_add φ _ _).symm
  have f (x : Color H E U s) :
      (projection D φ).field (restrictTail P φ) x = φ (D.field P x) := (map_add φ _ _).symm
  ext w
  rw [hits_iff,hits_iff]
  simp only [l,r,f,←map_add,h.eq_iff]
  rfl

end BOne.Screen
