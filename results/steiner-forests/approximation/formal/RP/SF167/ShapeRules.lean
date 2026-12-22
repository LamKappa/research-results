import RP.SF167.PublicRates
namespace R67.Price
noncomputable section
open Finset
open scoped Classical

def idle : Plan := ⟨0,d,0,0,0,0⟩
structure Timing (P : Plan) : Prop where
  lo : -a ≤ 2*P.c
  hi : P.c ≤ K
  x : 0 ≤ P.x
  y : 0 ≤ P.y
  z : 0 ≤ P.z
  U : 0 ≤ P.U
  total : P.x+P.y ≤ omega₀
  sub : P.z ≤ P.y
  variableTime : P.z+short ≤ omega₀
  cheap : P.z ≤ r*floorV
  a1 : 10*P.U ≤ a+P.c
  a2 : 6*P.U ≤ a-P.c
  a3 : 8*P.U ≤ a+2*P.c
  upper : P.c ≤ P.positive
  pos : 0 ≤ P.positive
  cap : P.positive ≤ K

theorem from_menu {P : Plan} {t : Role} (h : Permits t P) : Timing P := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,hp,hq,hr,hs,ht,hu,_⟩ := h.shape
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀,hp,hq,hr,hs,ht,hu⟩

theorem idle_ok : Timing idle := by
  constructor <;> norm_num [idle,d,a,activityRate,K,omega₀,r,floorV,short,grid]
theorem zero_ok (t : Role) : Permits t zero := blend_ok t []

theorem g0 : 0 < a := by norm_num [a,activityRate]
theorem gK : 2*K < a := by norm_num [K,a,activityRate,grid]
theorem c0 : 0 < K := by norm_num [K,grid]
theorem d0 : 0 ≤ d := by norm_num [d,grid]
theorem extraSlack : 2*omega₀ ≤ C := by norm_num [C,omega₀,grid]
theorem rate_le : R ≤ 2 := by norm_num [R,quoteCap]
theorem b0 : 0 < b₃ := by norm_num [b₃,grid]
theorem bRoom : b+omega₀≤1 := by norm_num [b,omega₀,grid]
theorem firstMass : 0 ≤ 1-omega₀-b₃ := by norm_num [omega₀,b₃,grid]
theorem secondMass : b ≤ 1-b₃ := by norm_num [b,b₃,grid]
theorem massQ : Q+β=1-omega₀ := by norm_num [Q,omega₀,β,grid]
theorem posβ : 0 ≤ β := by norm_num [β,grid]
theorem posω : 0 ≤ omega₀ := by norm_num [omega₀,grid]
theorem lowω : omega₀ < 1 := by norm_num [omega₀,grid]
theorem belowQ : Q ≤ 1 := by norm_num [Q,grid]

theorem role_primary {k : Kind} {t : Base} {j : State} {real : Bool} :
    role k t j real = .ordinary ↔ k.preferred = false := by
  unfold role
  cases k.preferred <;> simp
  split <;> simp
theorem role_upgrade {k : Kind} {t : Base} {j : State} {real : Bool}
    (he : role k t j real = .extra) :
    k.preferred=true ∧ j=.A ∧ t.send=true ∧ real=true := by
  unfold role at he
  split_ifs at he
  simp_all

end
end R67.Price
