import Candidate.CurrentMenu
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}


theorem to_cut (cur : Current R b H r W) (v : Rat) :
    openBill false holdLimit R b H r ≤
      nextBill false (R-r) (delayed b (R-r)) 0 v := by
  have c : Current R b 0 r W := ⟨cur.valid,cur.active,cur.remaining,cur.limited,Rat.le_refl,cur.bills⟩
  have f := forced_reserve c
  rw [openBill,amount,ite_eq_right (Rat.ne_of_gt cur.context.pos),ite_eq_right (by decide),
    ite_eq_right (Nat.lt_irrefl holdLimit),first_charge]
  by_cases e : R-r=0
  · rw [e,zero_nonpos] at f
    rw [e,amount,ite_eq_left rfl];exact f
  · have pos : 0<R-r := by have := cur.active;grind
    have := to_next pos (by decide : 0<5) (delayed b (R-r)) 0 v
    grind

theorem stay_target (cur : Current R b H r W) (pos : 0 < q) (lim : q ≤ 1) (afford : q*(r/R) ≤ b/R)
    (gain : S=Refill.saving q r W) (v : Rat) :
    unpaid 5 (n+1) (R-S) (b-q*r) 0 (r-S) ≤
      if S=r then nextBill false (R-r) (b-q*r) 0 v
      else openBill false (n+1) (R-S) (b-q*r) 0 (r-S) := by
  obtain ⟨_,_,l,rest⟩ := same_or_skip cur pos lim afford gain
  split
  · rename_i e
    have m := rest.resolve_left (fun g => by have := g.valid;grind)
    have u := to_next l (by decide : 0<5) (b-q*r) 0 v
    rw [unpaid,first_charge]
    have z : accrued (n+1) (r-S)=0 := by
      unfold accrued;rw [e,Rat.sub_self,Rat.mul_zero,Rat.div_def,Rat.zero_mul]
    rw [z];have := m.2;grind
  · rw [unpaid,openBill,amount,ite_eq_right (Rat.ne_of_gt l),ite_eq_right (by decide)]
    split
    · have := target_ge 5 (by decide) l (b-q*r) 0 (r-S);grind
    · exact Rat.le_refl

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {z : Refill.Payment V} {π : V → Rat} {time : Rat}

theorem Chosen.hold_paid_now (a : Chosen R b H r W c) (tag : c.tag=4) (step : n<holdLimit)
    (bill : Refill.Recorded d pool vs o left π time r H (part c R b r) 0 0 0 true z)
    (due : W=Refill.quote d pool o left π time) (v : Rat) :
    let q := part c R b r
    let S := z.2.1
    openBill false n R b H r ≤ S+
      (if S=r then nextBill false (R-r) (b-q*r) 0 v
       else openBill false (n+1) (R-S) (b-q*r) 0 (r-S)) := by
  have ⟨k,h,amount,_⟩ := a.funded (Nat.le_of_eq tag.symm)
  have ⟨x,y⟩ := a.stay tag
  have pos : 0 < part c R b r := by grind
  have update := real_hold bill due a.live pos h amount y
  have z0 : target R b H r ≤ R*chordQuote (b/R) (r/R) (part c R b r) (splitPrice W r) := by
    simpa [part,Code.value,tag] using a.pay
  have saved := bill.retained rfl
  have e := saved.1
  rw [←due] at e
  have early := paid_stay a.live x saved.2.2.1 n (winner (b/R) (H/R) (r/R)) (Rat.le_trans z0 update)
  have next := stay_target a.live (n:=n) pos h amount e v
  rw [current_charge a.live step]
  change target R b H r-risk b-accrued n r ≤ _ at early
  exact Rat.le_trans early (Rat.add_le_add_left.mpr next)

theorem Chosen.leave_paid_now (a : Chosen R b H r W c) (tag : 4<c.tag) (step : n<holdLimit)
    (bill : Refill.Recorded d pool vs o left π time r H (part c R b r)
      c.a (c.M (b/R) (r/R)) c.omega false z)
    (due : W=Refill.quote d pool o left π time) (v : Rat) :
    let D := b-part c R b r*r
    openBill false n R b H r ≤ z.2.1+
      nextBill (locked c.j) (R-r) (delayed D (R-r)) (balance z.2.2 D (R-r)) v := by
  obtain ⟨k,_,_,aff⟩ := a.funded (Nat.le_of_lt tag)
  have valid := (a.sold tag).1
  have update := real_sale bill due a.live valid c.sign
  have z0 := a.pay
  rw [sale_case tag] at z0
  have early := paid_sale a.live k n (winner (b/R) (H/R) (r/R)) (Rat.le_trans z0 update)
  have ids : c.j≤4 ∨ c.j=6 ∨ c.j=7 := by
    rcases valid with e|⟨e,_⟩ <;> omega
  have next := into_next (show 0 ≤ R-r by have := a.live.active;grind)
    (show 0 ≤ b-part c R b r*r by grind) ids z.2.2 v
  rw [current_charge a.live step]
  exact Rat.le_trans early (Rat.add_le_add_left.mpr next)

end OnlineRTSP.Listing

