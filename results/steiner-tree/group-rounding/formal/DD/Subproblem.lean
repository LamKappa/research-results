import DD.Group.Closing
import DD.Menu.Best
import DD.Menu.Bodies

/-! The explicit small-range algorithm. Its inputs never include a
comparison forest, LP solution, ordering advice, or expectation table. -/
namespace DD.Subproblem
open KSum Physical Normalize Finset Groups Menu Price
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {H : Network V E} {r : V} {G : Finset E} {U : List V} {vs : List V}
    {es : List E} {w : E → ℚ} {l : ℕ} {d R : ℝ}

def k (l : ℕ) := 2*l-2

def purchase (H : Network V E) (w : E → ℚ) (vs : List V) (es : List E)
    (U : List V) (r : V) (l : ℕ) :=
  LLP.entry id U (Menu.groups U (k l)) (fun a => {a}) w (Menu.offer H w vs es r (k l))

theorem bounded (estimate : Twig.Comparison)
    (ve : ∀ v, v ∈ vs) (ee : ∀ e, e ∈ es) (ll : 2 ≤ l)
    (ne : U.toFinset.Nonempty) (nr : r ∉ U.toFinset) (hc : ∀ i, 0 ≤ w i)
    (dn : 0 ≤ d) (rn : 0 ≤ R) (sm : d ≤ (2/3:ℝ)*η*R)
    (att : ∀ v, Route H (fun e => (w e:ℝ)) r v (l*d))
    (sep : Apart H (fun e => (w e:ℝ)) (insert r U.toFinset) R)
    (sp : spans H G (insert r U.toFinset)) :
    let P := purchase H w vs es U r l
    spans H P (insert r U.toFinset) ∧
    bill (fun e => (w e:ℝ)) P ≤ (beta+η)*bill (fun e => (w e:ℝ)) G := by
  have m := Menu.complete U (k:=k l) (by unfold k; omega)
  exact subproblem (pay:=offer H w vs es r (k l)) estimate m ll ne nr hc
    (fun i hi _ sub => offer_feasible ve ee hc (m.size _ hi) sub (m.contained i hi) sp)
    dn rn sm att sep sp

def lengthLimit (rho : ℕ) : ℕ := 3000000000000*rho

theorem capped (estimate : Twig.Comparison)
    (ve : ∀ v, v ∈ vs) (ee : ∀ e, e ∈ es)
    (rho : ℕ) (pos : 0 < rho)
    (ne : U.toFinset.Nonempty) (nr : r ∉ U.toFinset)
    (hc : ∀ i, 0 ≤ w i) (rn : 0 ≤ R)
    (att : ∀ v, Route H (fun e => (w e:ℝ)) r v (rho*(2*R)))
    (sep : Apart H (fun e => (w e:ℝ)) (insert r U.toFinset) R)
    (sp : spans H G (insert r U.toFinset)) :
    let P := purchase H w vs es U r (lengthLimit rho)
    spans H P (insert r U.toFinset) ∧
    bill (fun e => (w e:ℝ)) P ≤ (beta+η)*bill (fun e => (w e:ℝ)) G := by
  have lim : 2 ≤ lengthLimit rho := by unfold lengthLimit;omega
  have eq : (lengthLimit rho : ℝ) * (2/3*η*R) = rho*(2*R) := by
    unfold lengthLimit η
    push_cast;ring
  exact bounded (d:=2/3*η*R) estimate ve ee lim ne nr hc
    (by unfold η; positivity) rn le_rfl (by rw [eq];exact att) sep sp
end DD.Subproblem
