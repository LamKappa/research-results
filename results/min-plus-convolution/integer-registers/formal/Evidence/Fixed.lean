import Evidence.PageCost
import Evidence.Measured

namespace Evidence.Band
open RealT4 RealT4.AP MinPlus
noncomputable section

/-- One uniform construction, with the plan determined by the modulus.
All generators are computed by the sieve and order tests in Dispatch. -/
def transforms : Factory := fun p _ g =>
  ⟨Fast.lift (p-1) g⁻¹, Fast.chirp (p-1) g, Fast.depth (p-1), units p g⟩

theorem transforms_ok : Correct transforms := by
  intro p hp ho g hg
  have hodd : p%2=1 := by obtain ⟨k,hk⟩ := ho; omega
  have hz : g ≠ 0 := by
    intro h
    have he := hg.pow_eq_one
    have h₁ := hp.out.two_le
    rw [h,zero_pow (by omega : p-1 ≠ 0)] at he
    exact zero_ne_one he
  refine ⟨fun i j => Fast.lift (p-1) g⁻¹ (fun k => if k=j then 1 else 0) i,
    fun x _ hi => Fast.lift_eq (s:=p-1) g⁻¹ x hi,
    fun _ hi _ hj => Fast.lift_entry hodd (inv_ne_zero hz) hi hj,
    fun _ hi j _ => Fast.lift_bound (s:=p-1) g⁻¹ hi j,
    fun x _ hi => Fast.chirp_eq hodd hz x hi⟩

theorem transforms_price : Priced transforms := by
  intro p hp g u h
  have hs := (Nat.sub_le p 1).trans h
  have h₁ := hp.out.two_le
  have ht := Fast.fee_le hs h
  rw [show p-1+1=p by omega] at ht
  exact ⟨Fast.depth_le hs, (metered g (fun _ => 0) (fun _ => 0)).2.2.2.2.trans ht⟩

end
end Evidence.Band
