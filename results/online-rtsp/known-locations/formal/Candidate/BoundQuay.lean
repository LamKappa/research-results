import Candidate.ShowDock
import Candidate.AccountLaws
namespace OnlineRTSP.Controller
open Network Geo Deterministic
variable {n J : Nat} {d : Data n} {r : Calendar n} {u k w : Rat}

variable {m : MapData n}

theorem actual_dock (v : UnitInput m J) (sm : m.routeCost≤45/100) (no : m.ready J r=false) :
    Advance.Dock.Certified (quay m J r) (reveal r) (OPT m.data r) := by
  let a := m.first v sm
  let b := a.atBase r
  have q := return_start v sm no
  obtain ⟨book,legal,u,l,_,_,_,_,_,support⟩ := Bit.Arrival.sound b (a.next_ready r no)
  obtain ⟨data,_,_,funded⟩ := support
  have pr := data.1
  have g := v.proper.geom
  refine ⟨q,book,?_,rfl,legal,u,l,data.2.2.1,?_⟩
  · unfold Geo.current at pr
    rw [balance_actual] at pr
    exact pr
  · intro x hit pos k mem
    let T := quay m J r
    have p : (house T.d T.seeds T.late x).isSome=true := pos
    cases e : house T.d T.seeds T.late x with
    | none => rw [e] at p;contradiction
    | some v0 =>
      have ok := q.metric.assembly.coarse.ok.label e
      have c := (paired_back q.metric.assembly (active_subset T.d T.pool T.seeds T.late T.o T.done hit)
        ok).mp e
      have ch := funded v0 ok
      change center T.d T.seeds T.late T.o v0=x at c
      have z := ch (c.symm ▸ hit) k mem
      let sale := Geo.fetchSale (Geo.storedSales T.d T.pool T.seeds T.early T.late T.o (reveal r)
        T.time T.left) x k
      have r0 : sale=T.paidArc (reveal r) x k := read_sale q.all _ _ _ _ _ _ _ _ _ mem
      have eq : T.rings x=T.left x := by simp only [Advance.Dock.rings,collectLeft,e,Option.isSome_some,ite_true]
      rw [←r0,eq]
      unfold sale
      rw [←c]
      exact z

end OnlineRTSP.Controller

