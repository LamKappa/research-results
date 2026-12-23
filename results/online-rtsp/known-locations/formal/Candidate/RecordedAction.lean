import Candidate.ReadTest
namespace OnlineRTSP.Bit
open Stack Deterministic
variable {I J A : Type} {N : I→Nat} {s : I→Expr} {z : I→Record16} {p : I→Cash}
    {c : I→Halves} {clock : I→Rat} {a : I→Test} {loc : I→Point} {q : Index} {flag : I→Bool}

theorem Board.premium_head {u v : I→Rat} (a : Board N s z) (k j : Index)
    (cost : Ready N s u) (rate : Ready N s v) :
    Ready N s (fun i => (z i).remain j + if k=j then u i-v i else 0) := by
  exact ((a.remain j).ratAdd ((a.F.const (decide (k=j))).ite (cost.ratSub rate)
    (a.F.const 0))).same (fun _ => by simp)

theorem Board.for_action (a : Board N s z) (b : Pocket N s p) (j : Children N s c)
    (read : Ready N s clock) (act : Action) :
    Check N s z (fun i => act.quote (z i) (p i) (c i) (clock i)) := by
  cases act with
  | direct =>
    exact ⟨⟨ordinary,fun _ => rfl⟩,a.F.const 0,a.F.const 0,a.R,a.F.const 0,a.V.ratAdd a.sigma,
      Check.single (a.F.const 0)⟩
  | child k t => exact a.regular (j.length k t) (j.loss k t)
  | bulk f q => exact a.regular (a.scalar q) (a.bulkAmount b f q)
  | measured k q =>
    exact a.regular ((a.R.const q).ratMul (a.remain k))
      ((a.R.const (capRate q)).ratMul (b.fresh k))
  | keep w sel q =>
    exact ⟨⟨mainRows w,fun _ => rfl⟩,a.bulkAmount b false q,a.scalar q,a.subset sel,a.F.const 0,
      a.V.ratAdd a.sigma,⟨Deterministic.members sel,_,a.remain,fun _ => rfl⟩⟩
  | mix w v n k q f =>
    have fee := a.part b k q f
    have use := (a.F.const q).ratMul (a.remain k)
    refine ⟨⟨mixTable w v,fun _ => rfl⟩,(Pocket.reserveBig a b n).ratAdd fee,
      (a.subset (outside n)).ratAdd use,((a.subset (inner n)).ratSub use).ratAdd fee,
      a.F.const 0,a.V.ratAdd a.sigma,?_⟩
    exact ⟨Deterministic.members (inner n),fun i j => (z i).remain j+
      if k=j then (partPrice k q f).value (z i) (p i)-q*(z i).remain k else 0,
      fun j => a.premium_head k j fee use,fun _ => rfl⟩
  | front l k j q f =>
    have fee := a.frontCost b k q f
    have use := (a.F.const q).ratMul (a.remain k)
    have more := a.second read
    exact ⟨⟨l,fun _ => rfl⟩,fee,use,(a.R.ratSub use).ratAdd fee,more,a.V.ratAdd more,
      Check.single (a.premium_head k j fee use)⟩

end OnlineRTSP.Bit

