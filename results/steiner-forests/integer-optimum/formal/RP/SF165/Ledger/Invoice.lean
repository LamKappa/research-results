import RP.SF165.Ledger.Channels

namespace R65.Ledger.Channel
noncomputable section
open scoped Classical
open Rate
variable {k : Kind} {P : Plan} {s x q f : ℚ} {v : Bool}

theorem max_of_regular {p r a : ℚ} {l : Bool} :
    max p r ≤ if l then max (max p r) a else max p r := by
  split
  · exact le_max_left ..
  exact le_rfl

theorem remote (hk : k ≠ .capOrd) :
    (tierB P s v).due f q + P.lam*Rate.back f q ≤ invoice k s f q v P := by
  rw [invoice,ite_eq_right (by simp [hk]),regularDue]
  refine le_trans (b:=((f-min q f)*B1 s v P + min q f*B2 v P+P.lam*back f q) -
    P.rho - spare f q*(psi s P-P.rho)) ?_ ?_
  · simp only [due,tierB]
    exact le_of_eq (by ring)
  exact sub_le_sub_right (sub_le_sub_right ((le_max_left _ _).trans max_of_regular) _) _

theorem local_quote (hk : k ≠ .capOrd) :
    (tierE P s v).due f q ≤ invoice k s f q v P := by
  rw [invoice,ite_eq_right (by simp [hk]),regularDue]
  exact sub_le_sub_right (sub_le_sub_right ((le_max_right _ _).trans max_of_regular) _) _

theorem high_quote (hf : f=1) (hq : q ≤ 1) : (cap P).due f q ≤ invoice .capOrd s f q v P := by
  subst f
  simp only [invoice,beq_self_eq_true,ite_true,ordinaryCapDue,due,cap]
  have he : (1-min q 1)*(P.half+P.L)+min q 1*(P.half+P.L+(P.z/2-P.rho)) -
    0 - spare 1 q*(0-0) = P.half+P.L+min q 1*(P.z/2-P.rho) := by ring
  rw [he,min_eq_left hq]
  split
  · exact (show _ from le_max_left ..)
  exact le_rfl

theorem silent_quote (hf : k.pr=false → f=1) :
    (held P s x).due f 1 ≤ invoice k s f 1 v P + x*f := by
  rw [invoice]
  split
  next h =>
    obtain rfl := beq_iff_eq.mp h
    rw [hf (by rfl)]
    simp only [due,held,ordinaryCapDue,decide_true,ite_true,spare,sub_self,max_self]
    linarith only [le_max_right (P.half+P.L+1*(P.z/2-P.rho)) (P.half+P.J-P.rho)]
  simp only [due,held,regularDue,decide_true,ite_true]
  refine le_trans (b:=f*(P.half+P.J) - P.rho - spare f 1*(psi s P-P.rho) + x*f) ?_ ?_
  · exact le_of_eq (by ring)
  exact add_le_add (sub_le_sub_right (sub_le_sub_right (le_max_right _ _) _) _) le_rfl

end
end R65.Ledger.Channel
