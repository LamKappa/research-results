import DD.Early.Prices
namespace DD.Early.Site
open KSum Finset Twig Budget Clock Price
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} (c : Site V)

theorem piece (l : ℝ) (S : Finset V) :
    kink c.d c.k l (c.sumY S) = c.sumY S - c.z + c.openDrop S - q l*c.after S := by
  have e : min c.z (c.limited S) = min c.d (c.sumY S) := by
    rw [limited,←min_assoc,min_comm c.z c.k];rfl
  have v : c.after S = c.limited S - min c.z (c.limited S) :=
    slack_diff (c.limited S) c.z
  rw [c.kink_id,v,openDrop,e,limited,q];ring

theorem mean_kink (A : World V ι) (l : ℝ) :
    A.mean l (fun S => kink c.d c.k l (c.sumY S)) =
      wsum A c.i c.a l + wsum A c.j c.b l - c.z +
      A.mean l c.openDrop - q l*A.mean l c.after := by
  simp_rw [c.piece l]
  rw [Lin.sub,Lin.add,Lin.sub,A.const,Lin.mul]
  have e : A.mean l c.sumY = wsum A c.i c.a l + wsum A c.j c.b l :=
    Lin.add _ (fun S => (quote S c.i c.a).carry) (fun S => (quote S c.j c.b).carry)
  rw [e]

variable {c}
theorem OK.exact (h : c.OK A) (l : ℝ) :
    c.firstTerm A l = c.nominalCash l - c.opening A l - c.innerRed A l - c.pressure A l := by
  rw [firstTerm,h.spent,psi,psi,psi,h.r_eq,h.sort,h.afterCost,nominalCash,
    opening,innerRed,pressure,c.mean_kink]
  have e : c.a+c.i.near = c.left := rfl
  have k : c.b+c.j.near = c.right := rfl
  rw [e,k,show slack c.i c.a = c.u from rfl,show slack c.j c.b = c.v' from rfl,
    rho,g,Price.q]
  ring

theorem OK.price (h : c.OK A) :
    Budget.early (c.firstTerm A) = c.price0 - Budget.early (c.opening A) -
      Budget.early (c.innerRed A) - Budget.early (c.pressure A) := by
  have e := funext h.exact
  rw [e,Lin.sub,Lin.sub,Lin.sub,c.nominal_cost]

theorem OK.ledger (h : c.OK A) :
    charged A c.tree c.w = charged A c.i c.a + charged A c.j c.b +
      (c.price0 - Budget.early (c.opening A) - Budget.early (c.innerRed A) -
        Budget.early (c.pressure A)) := by
  rw [c.fork_price,h.price]
end
end DD.Early.Site
