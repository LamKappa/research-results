import Candidate.Offline2087.Accrued
import Candidate.Offline2087.Proportion

namespace Offline2087.Channel.Layers
open OnlineRTSP OnlineRTSP.Network Offer Price

variable {V : Type} [DecidableEq V] (L : Layers V)

def offered (d : Space V) (h : Rat) : Offer.Flow V :=
  ⟨L.vs,L.ports,L.root,Network.complete L.vs,L.slots,L.expenses,L.rights,fare d,h⟩

structure Timed (d : Space V) : Prop extends L.Good where
  covers : Offer.covers 0 L.slots
  bands : ∀ s ∈ L.slots, Pieces.Clean s
  budget : ∀ s ∈ L.slots, pay (Network.complete L.vs) (L.price s) (fare d) ≤ s.amount

variable {L} {d : Space V} {h : Rat}

theorem Timed.fee (a : L.Timed d) (s) (m : s ∈ L.slots) :
    pay (Network.complete L.vs) (L.expenses s) (fare d) ≤ s.amount := by
  rw [expenses,sum_collapse a.full _ _ (fun e => d.symm ..) d.diag]
  exact a.budget _ m

theorem related (L : Layers V) (d : Space V) (h : Rat) :
    forwardFlow L (L.offered d h) := ⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩

theorem Timed.data (a : L.Timed d) (big : 36/25<h) (small : h≤3/2) :
    (L.offered d h).Data := by
  have tags (s) (m : s ∈ L.slots) := (a.bands s m).tagged
  refine ⟨a.first,fun _ _ => a.full _,a.clean,fun v _ => a.toGood.ordered v,
    fun _ _ => d.pos ..,fun s m e _ => collapse_nn (a.nonneg s m) L.vs e,a.covers,big,small,tags,
    fun s m => (a.bands s m).phase big small,a.fee,
    Pieces.total_cost a.covers a.bands a.fee,?_⟩
  intro j _
  change Tax.Data L.vs L.ports (Network.complete L.vs)
    (Tax.before (group L.slots L.expenses) j) (Tax.beyond (group L.slots L.expenses) j)
    (fun v => L.rights v j)
  obtain ⟨p,q⟩ := bundle_used (j:=j) tags
  rw [p,q]
  refine ⟨fun _ _ => ⟨a.full _,a.full _⟩,fun _ _ => a.toGood.nonneg_bundle _ _,
    fun _ _ => a.toGood.nonneg_bundle _ _,?_⟩
  intro S outside v _ hit
  have z : v ∉ L.ports := fun m => by have := outside v m;grind
  have x := a.toGood.cut (used j) S outside v hit
  have y := a.toGood.cut (fun s => !used j s) S outside v hit
  have u := L.split_credit (used j) v
  rw [a.sum,ite_eq_right z] at u
  have v₀ : (L.rights v j).value=L.credit (used j) v := a.toGood.income v j
  rw [v₀];grind

def dummy (L : Layers V) (d : Space V) := L.offered d (3/2)
def staticLength (L : Layers V) (d : Space V) :=
  via d L.root L.root ((L.dummy d).ordinary d)
def extent (L : Layers V) (d : Space V) := min (L.staticLength d) ((L.dummy d).M+1/2)
def flow (L : Layers V) (d : Space V) := L.offered d (L.extent d)

theorem Timed.static (a : L.Timed d) {tree : Graph V} (k : Covers L.ports [L.root] tree) :
    (L.root :: (L.dummy d).ordinary d).Perm L.vs ∧ (L.dummy d).M≤1 ∧
      L.extent d ≤ 3/2 ∧ L.extent d ≤ (L.flow d).M+1/2 ∧
      L.extent d ≤ L.staticLength d ∧ L.staticLength d ≤ L.extent d + 2*sumOn tree (fare d) := by
  have c : (L.dummy d).Data := a.data (by decide +kernel) Rat.le_refl
  have f := c.static_order (d:=d) a.full rfl k
  have v : L.staticLength d ≤ (L.dummy d).M+1/2+2*sumOn tree (fare d) := f.2
  have p : 0≤sumOn tree (fare d) := nn_sum (fun _ _ => d.pos ..)
  have q := c.cheap
  have eq : (L.flow d).M=(L.dummy d).M := rfl
  rw [eq,extent]
  exact ⟨f.1,q,by grind,by grind,by grind,by grind⟩

theorem Timed.windows (a : L.Timed d) (big : 36/25<L.extent d) :
    (L.flow d).Data := by
  have u : (L.dummy d).Data := a.data (by decide +kernel) Rat.le_refl
  have k := u.cheap
  exact a.data big (by unfold extent;grind)

end Offline2087.Channel.Layers

namespace Offline2087.Color.System
open OnlineRTSP OnlineRTSP.Network
variable {C V : Type} [DecidableEq V] [DecidableEq C] {a : System C V} {q : Fraction C V}

theorem Schedule.timed (h : a.Schedule) (v : a.Valid q) {need : V → Nat}
    (eligible : ∀ c x, a.eligible c x=true → need x≤a.rank c) {d : Space V}
    (e : a.cost=fare d) : (a.layers q need).Timed d :=
  ⟨h.good v eligible,h.plan.1,h.plan.2.2,fun s m => by rw [←e];exact h.budget v m⟩
end Offline2087.Color.System
