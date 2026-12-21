import Word3.LinkPad

/-! Algebraic meaning of the zero-filled prefixes. Appending zero
blocks preserves the original high and low equations exactly. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}
namespace Pad
open Rank

variable {h l t n a : ℕ} {α : Type} (X : Data α p n) (P : Rank.Plan p n h (l+t))
    (hh : h ≤ highRows p m a) (hl : l ≤ lowRows p m a)

def expanded : Rank.Plan p n (highRows p m a) (lowRows p m a) :=
  ⟨(extend p hh).comp P.high,(extend p hl).comp (Rank.middleMap l t P)⟩

def labels : Physical p m a α t :=
  projected X (packed (split p m a) (expanded P hh hl)) (Rank.tailMap l t P)

theorem low_iff (u v : Dig p n) :
    P.low u = P.low v ↔
      Rank.middleMap l t P u = Rank.middleMap l t P v ∧ Rank.tailMap l t P u = Rank.tailMap l t P v := by
  constructor
  · intro eq
    constructor <;> funext i
    · exact congrFun eq ⟨t+i.val,by omega⟩
    · exact congrFun eq ⟨i.val,by omega⟩
  · rintro ⟨mid,tail⟩
    funext i
    by_cases hi : i.val<t
    · exact congrFun tail ⟨i.val,hi⟩
    · let j : Fin l := ⟨i.val-t,by omega⟩
      have h := congrFun mid j
      let v' : Fin (l+t) := ⟨t+j.val,by omega⟩
      have he : i=v' := Fin.ext (Nat.add_sub_of_le (by omega : t ≤ i.val)).symm
      rw [he]
      exact h

theorem full_iff (u v : Dig p n) :
    P.full u = P.full v ↔
      (expanded P hh hl).full u = (expanded P hh hl).full v ∧
      Rank.tailMap l t P u = Rank.tailMap l t P v := by
  change (P.high u,P.low u) = (P.high v,P.low v) ↔
    (extend p hh (P.high u),extend p hl (Rank.middleMap l t P u)) =
      (extend p hh (P.high v),extend p hl (Rank.middleMap l t P v)) ∧ _
  rw [Prod.mk.injEq,Prod.mk.injEq,(inject hh).eq_iff,(inject hl).eq_iff,low_iff,and_assoc]

theorem test (x y c : α) (e : Dig p h) :
    let L := labels X P hh hl
    (L.x x).1 = highMap p m a (extend p hh e) ∧ L.x x+L.y y=L.z c ↔
      P.high (X.x x)=e ∧ P.full (X.x x)+P.full (X.y y) = P.full (X.z c) := by
  intro L
  have he : (L.x x).1 = highMap p m a (extend p hh e) ↔ P.high (X.x x)=e :=
    ((highMap p m a).injective.eq_iff (a:=extend p hh (P.high (X.x x)))).trans
      (inject hh).eq_iff
  refine and_congr he ?_
  rw [←map_add]
  have g := label_test (packed (split p m a) (expanded P hh hl)) (Rank.tailMap l t P)
    (X.x x) (X.y y) (X.z c)
  rw [packed_eq,←full_iff] at g
  exact g

theorem weighted (c : α) (e : Dig p h) (fa fb : α → ℤ) :
    let L := labels X P hh hl
    let y := highMap p m a (extend p hh e)
    Probe.Cell L fa fb c y.1 y.2 = X.weighted P c e fa fb := by
  intro L y
  have eq : X.selectedCell P c e =
      (L.left ×ˢ L.right).filter fun r =>
        (L.x r.1).1=y ∧ L.x r.1 + L.y r.2 = L.z c := by
    ext r
    rw [Data.selectedCell,Rank.fiber,mem_filter,Data.records,mem_kept,
      Rank.residual,map_sub,map_add,sub_eq_zero,mem_filter,mem_product]
    have link := test X P hh hl r.1 r.2 c e
    exact ⟨fun h => ⟨h.1.1,link.mpr ⟨h.2,h.1.2⟩⟩,
      fun h => ⟨⟨h.1,(link.mp h.2).2⟩,(link.mp h.2).1⟩⟩
  rw [Data.weighted,eq,sum_filter,sum_product]
  unfold Probe.Cell
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact if_congr Iff.rfl rfl rfl

end Pad
end Word3.Probe.Link.Launch
