import RP.Tempo.Navigate
namespace Tempo
open QCode
open scoped Classical
noncomputable def test (p : Prop) : Word := flag p

def Judge {I : Type} (m : Scale) (x : I → Word) (p : I → Prop) :=
  Fast m x (fun i => test (p i))

@[simp] theorem test_yes {p : Prop} (h : p) : test p = [1] := by simp [test,flag,h]
@[simp] theorem test_no {p : Prop} (h : ¬p) : test p = [0] := by simp [test,flag,h]
theorem flag_eq (p : Prop) [Decidable p] : flag p = test p := by
  by_cases hp : p <;> simp [flag,hp]
theorem measured_test {I : Type} {m : Scale} (s : I → ℕ) (p : I → Prop) :
    Measured s m (fun i => test (p i)) := by
  apply Small.mono (Small.const s (m.volume 0 + m.volume 1))
  intro i
  dsimp only
  by_cases hp : p i
  · rw [test_yes hp,Scale.more,Scale.empty];omega
  rw [test_no hp,Scale.more,Scale.empty];omega

variable {I J : Type} {A : I → Type} {m : Scale} [∀ i,QCode (A i)]
    {x : I → Word} {y : J → Word} {p q : I → Prop} {j : J → I}
    {v z : (i:I) → A i}

namespace Judge
theorem use (h : Judge m x p) : Fast m x (fun i => test (p i)) := h
theorem via (h : Judge m x p) (a : Refines m x y j) : Judge m y (fun i => p (j i)) :=
  a.get.thenDo (h.use.pull j)
theorem restrict (h : Judge m x p) (q : I → Prop) :
    Judge m (fun i : Subtype q => x i) (fun i => p i) := h.use.lift
theorem fixed (m : Scale) (x : I → Word) (p : Prop) : Judge m x (fun _ => p) :=
  Fast.fixed _ _ _
theorem iff (h : Judge m x p) (hx : ∀ i,p i ↔ q i) : Judge m x q :=
  h.use.change fun i => congrArg test (propext (hx i))

theorem split (h : Judge m x p) {w : I → Word}
    (a : Fast m (fun i : Subtype p => x i) (fun i => w i))
    (b : Fast m (fun i : Subtype (fun i => ¬p i) => x i) (fun i => w i)) :
    Fast m x w := Fast.casesOn (p:=p) (y:=w) (h.use.change fun _ => (flag_eq _).symm) a b

theorem cases (h : Judge m x p)
    (a : Ready m (fun i : Subtype p => x i) (fun i => v i))
    (b : Ready m (fun i : Subtype (fun i => ¬p i) => x i) (fun i => v i)) :
    Ready m x v := h.split (w:=fun i => word (v i)) a b

theorem ite [DecidablePred p] (h : Judge m x p) (a : Ready m x v) (b : Ready m x z) :
    Ready m x (fun i => if p i then v i else z i) := by
  apply h.cases
  · exact (a.pull _).change (fun i => (ite_eq_left i.property).symm)
  · exact (b.pull _).change (fun i => (ite_eq_right i.property).symm)

theorem neg (h : Judge m x p) : Judge m x (fun i => ¬p i) := by
  apply h.split (w:=fun i => test (¬p i))
  · exact (Fast.fixed m _ [0]).change fun i => (test_no (not_not.mpr i.property)).symm
  · exact (Fast.fixed m _ [1]).change fun i => (test_yes i.property).symm

theorem and (h : Judge m x p) (g : Judge m x q) : Judge m x (fun i => p i ∧ q i) := by
  apply h.split (w:=fun i => test (p i ∧ q i))
  · exact (g.use.pull _).change fun i => by simp only [i.property,true_and]
  · exact (Fast.fixed m _ [0]).change fun i => (test_no (fun he => i.property he.1)).symm

theorem or (h : Judge m x p) (g : Judge m x q) : Judge m x (fun i => p i ∨ q i) :=
  (h.neg.and g.neg).neg.iff fun i => by tauto
end Judge

theorem Fast.lex {y : I → Word} (h : Fast m x y) {z : I → Word} (g : Fast m x z) :
    Judge m x (fun i => y i ≤ z i) :=
  (h.both g).thenDo (Fast.atom .lex (by intro i;simp only [Op.effect,first_pair,rest_pair,flag_eq])
    (measured_test ..))

theorem Ready.eq (h : Ready m x v) (g : Ready m x z) :
    Judge m x (fun i => v i = z i) :=
  ((h.use.lex g.use).and (g.use.lex h.use)).iff (fun _ => le_antisymm_iff.symm.trans sep.eq_iff)

theorem Ready.ne (h : Ready m x v) (g : Ready m x z) :
    Judge m x (fun i => v i ≠ z i) :=
  (h.eq g).neg

end Tempo
