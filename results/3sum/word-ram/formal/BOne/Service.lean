import BOne.TrialService

/-! One weighted local instruction tree suffices for all indicator
and terminal calls. Neither application supplies a cost-free operation.
Both use the same exponent for the pre-translation local computation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8300
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Deploy
variable {κ p m k w U K : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

namespace Body
variable (x : Setup.Data T w) (q : Main.Mask x)

theorem end_room (h : K ≤ x.n) :
    Main.launch x + (K + (x.turn q).z^Physical.Task.reserved) ≤ Main.span x := by
  have e := Main.emit_room x h
  rw [Main.level_turn]
  unfold Main.span
  exact le_trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.le_add_right K (Main.width x)) _) _) e

theorem source_space :
    Main.unit x + x.inst.a + x.inst.b ≤ Main.launch x := by
  have := x.ok.lengthA
  have := x.ok.lengthB
  unfold Main.launch
  omega

theorem lead_bound : Main.launch x ≤ (x.n+2)^4 := by
  have h := Main.word x
  have hx := x.bound
  have t : x.n+2 ≤ (x.n+2)^2 := Nat.le_self_pow (by decide) _
  have e : Main.launch x ≤ 4*(x.n+2)^2 := by unfold Main.launch;omega
  apply e.trans
  have r : 4 ≤ (x.n+2)^2 := by omega
  exact (Nat.mul_le_mul_right _ r).trans_eq (pow_add _ 2 2).symm

theorem final_rate (v : ℕ) :
    charge (x.turn q).n ((x.turn q).z^Physical.Task.steps) v ≤ charge x.n (Main.cost x) v := by
  rw [Main.level_turn]
  have h : x.z^Physical.Task.steps ≤ Main.cost x :=
    Nat.pow_le_pow_right x.positive (by decide : Physical.Task.steps ≤ Main.tick)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)

def last (A : Body T w U) : Main.Terminal T w U where
  K := A.K
  body := A.actual
  e := A.price
  eW := A.degree
  run := by
    intro D x q y f g hn hd hs hb hf hg fixed params l r _ _ safe
    let j := Main.J x q
    let z : Page T w U :=
      ⟨x.turn q,rounded x q,j.h,j.l,j.t,Main.selected x q,le_rfl,le_rfl,le_rfl,
       fixed_small x q,Main.unit x,Main.launch x,hb,source_space x,lead_bound x,f,g,hf,hg⟩
    have mem : z.Stored y := ⟨fixed.state.fixed.inputs,fixed.state.fixed.saved,
      fixed.state.labels,fixed.state.counts,params.loc,params.target,l,r⟩
    let L : Device := ⟨D.input,D.length,Main.span x,D.limit⟩
    obtain ⟨out,t,h,fee,ans,keep,shield⟩ :=
      A.serve z L y hn hd (end_room x q hn) hs mem safe
    exact ⟨out,t,h,fee.trans (final_rate x q _),ans,keep,shield⟩

theorem devices (A : Body T w (Main.U κ p w)) :
    Nonempty (Caller.Devices T w) :=
  ⟨⟨A.first.some,A.last⟩⟩

end Body

def Uniform (κ w : ℕ) :=
  ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ m k : ℕ, ∃ T : Setup.Rig κ p m k,
    Nonempty (Body T w (Main.U κ p w))

theorem use_body (h : ∀ a b, 0 < a → Uniform a b) : ThreeList := by
  apply Caller.reduce
  intro a b ha
  obtain ⟨q,hq,m,k,T,⟨A⟩⟩ := h a b ha
  exact ⟨q,hq,m,k,T,A.devices⟩

end BOne.Window
