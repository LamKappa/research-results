import Candidate.Offline2087.PanelInput
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Price Payment

open Tail (q p g)
namespace Desk
variable {I : Type} {n : I → Nat} {s : I → Expr} {u : I → Nat} {z : I → Rat}
    {X Y : I → Vector3}
theorem triple (v : ∀ j, Ready n s (fun i => X i j)) : Ready n s (fun i => sum3 (X i)) :=
  ((v 0).ratAdd (v 1)).ratAdd (v 2)

theorem factor_code (k : Ready n s u) (j : Nat) (c : Ready n s z) :
    Ready n s (fun i => takeFactor (u i) j (z i)) :=
  ((k.le (k.const j)).ite ((k.const (1:Rat)).ratSub c) (k.const 1)).same
    (fun _ => by simp only [takeFactor,decide_eq_true_eq])

theorem residual_code (k : Ready n s u) (v : ∀ j, Ready n s (fun i => X i j)) :
    Ready n s (fun i => residual (u i) (X i)) := by
  have qx (j) := (k.const q).ratMul (v j)
  exact ((factor_code k 0 (qx 0)).ratMul (factor_code k 1 (qx 1))).ratMul
    (factor_code k 2 ((qx 2).ratAdd ((k.const p).ratMul (v 0))))

theorem late_fee (k : Ready n s u) (v : ∀ j, Ready n s (fun i => X i j))
    (w : ∀ j, Ready n s (fun i => Y i j)) :
    Ready n s (fun i => C (u i) (X i) (Y i)) := by
  apply triple (X:=fun i j => latePiece (u i) j (X i) (Y i))
  intro j
  have t := (k.const g).ratMul ((v j).ratMax (w j))
  exact (((k.const j).lt k).ite t (k.const 0)).same
    (fun i => by simp only [latePiece,xy,decide_eq_true_eq])

theorem early_fee (k : Ready n s u) (v : ∀ j, Ready n s (fun i => X i j))
    (w : ∀ j, Ready n s (fun i => Y i j)) :
    Ready n s (fun i => B (u i) (X i) (Y i)) := by
  apply triple (X:=fun i j => earlyPiece (u i) j (X i) (Y i))
  intro j
  have t := (k.const g).ratMul ((v j).ratMax (w j))
  exact (((k.const j).lt k).ite (k.const 0) t).same
    (fun i => by simp only [earlyPiece,xy,decide_eq_true_eq])

theorem clamp_code (v : Ready n s z) : Ready n s (fun i => clamp (z i)) :=
  ((((v.const 0).ratLe v).and (v.ratLt (v.const 1))).ite v (v.const 0)).same
    (fun i => by simp only [clamp,decide_eq_true_eq,Bool.and_eq_true])

theorem toss_code {x : I → Rat} (a : Ready n s x) (v : Ready n s z) :
    Ready n s (fun i => toss (x i) (z i)) :=
  (((clamp_code v).ratLt a).ite (v.const (1:Rat)) (v.const 0)).same
    (fun i => by simp only [toss,decide_eq_true_eq])

structure Bill {I : Type} (n : I → Nat) (s : I → Expr) (a : I → Arc) : Prop where
  cost : Ready n s (fun i => (a i).cost)
  band : Ready n s (fun i => (a i).band)
  first : Ready n s (fun i => (a i).first)
  child : ∀ j, Ready n s (fun i => values (a i).X j)
  parent : ∀ j, Ready n s (fun i => values (a i).Y j)
  dep : ∀ j, Ready n s (fun i => (a i).minor j)
  shadow : ∀ j, Ready n s (fun i => ((a i).law j).mean ((a i).diff j))
  adjustment : ∀ j, Ready n s (fun i => (a i).fuel j ((a i).minor j))

namespace Bill
variable {a : I → Arc} {direct : I → Bool}
theorem inside (k : Ready n s u) (j : Nat) (c : Ready n s z) :
    Ready n s (fun i => if j<u i then z i else 0) :=
  (((k.const j).lt k).ite c (c.const 0)).same (fun i => by simp only [decide_eq_true_eq])

theorem depth (h : Bill n s a) : Ready n s (fun i => (a i).depthFee) :=
  (h.band.const (2*g)).ratMul (triple (X:=fun i => (a i).depth)
    (fun j => inside h.band j (h.dep j)))

theorem prize (h : Bill n s a) : Ready n s (fun i => (a i).prize) := by
  have l := late_fee (X:=fun i => values (a i).X) (Y:=fun i => values (a i).Y)
    h.band h.child h.parent
  have r := early_fee (X:=fun i => values (a i).X) (Y:=fun i => values (a i).Y)
    h.band h.child h.parent
  exact h.cost.ratMul ((((h.cost.const 1).ratAdd r).ratSub l).ratAdd h.depth)

theorem lower (h : Bill n s a) : Ready n s (fun i => (a i).minimum) := by
  have l := late_fee (X:=fun i => values (a i).X) (Y:=fun i => values (a i).Y)
    h.band h.child h.parent
  have v := triple (X:=fun i => (a i).phi) (fun j => inside h.band j (h.shadow j))
  have t := triple (X:=fun i => (a i).deltaAt) (fun j => inside h.band j (h.adjustment j))
  exact ((h.cost.ratMul l).ratAdd ((h.cost.const g).ratMul v)).ratSub ((h.cost.const g).ratMul t)

theorem quote (h : Bill n s a) (v : Ready n s direct) :
    Ready n s (fun i => (a i).value (if direct i then 0 else (a i).misses)) := by
  have missed := residual_code (X:=fun i => values (a i).X) h.first h.child
  exact h.lower.ratAdd ((v.ite (v.const 0) missed).ratMul h.prize)
end Bill
end Desk
end Offline2087.Channel
