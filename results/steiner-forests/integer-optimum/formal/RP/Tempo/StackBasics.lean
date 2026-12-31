import RP.Tempo.Spine
namespace Tempo.Stack
open Port Bin Cell

def getLeft := Cmd.branch data .one (.pop data ⨟ save ⨟ erase ⨟ back) .skip
def getRight := Cmd.branch data .one (.pop data ⨟ erase) .skip
def putCell (v : Cell) := erase ⨟ print v.wire

theorem ident : Models .arg .skip 100 := by
  intro x A B P
  exact (Does.byTime (.skip _)).enlarge (by simp only [Code.run,tick,fee];omega)

theorem constant (v : Cell) : Models (.const v) (putCell v) 100 := by
  intro x A B P
  exact ((erase_ok x A B P).next (print_ok _ _ _ v.wire)).enlarge
    (by simp only [Code.run,tick,price,fee];omega)

theorem left : Models .left getLeft 100 := by
  intro x A B P
  cases x with
  | tip =>
    have h : Does getLeft (state (tip.wire++A) B P) (state (tip.wire++A) B P) 2 :=
      (Does.byTime (.skip _)).no rfl
    exact h.enlarge (by simp only [Code.run,tick,fee];omega)
  | node a b =>
    have h := (unmark (a.wire++(b.wire++A)) B P true).next
      ((save_ok a _ _ _).next ((erase_ok b _ _ _).next (back_ok a _ _ _)))
    have g : Does getLeft _ _ _ := h.yes rfl
    simp only [Code.run,tick,low,wire,List.cons_append,List.append_assoc]
    exact g.enlarge (by simp only [price,fee,wire,List.length_cons,List.length_append];omega)

theorem right : Models .right getRight 100 := by
  intro x A B P
  cases x with
  | tip =>
    have h : Does getRight (state (tip.wire++A) B P) (state (tip.wire++A) B P) 2 :=
      (Does.byTime (.skip _)).no rfl
    exact h.enlarge (by simp only [Code.run,tick,fee];omega)
  | node a b =>
    have h := (unmark (a.wire++(b.wire++A)) B P true).next (erase_ok a _ _ _)
    have g : Does getRight _ _ _ := h.yes rfl
    simp only [Code.run,tick,high,wire,List.cons_append,List.append_assoc]
    exact g.enlarge (by simp only [price,fee,wire,List.length_cons,List.length_append];omega)

variable {a b : Code} {p q : Cmd} {K L : ℕ}
theorem seq_ok (h : Models a p K) (g : Models b q L) :
    Models (.seq a b) (p ⨟ q) (K+L+100) := by
  intro x A B P
  apply (bind_cost (h x) (g (a.run x).1) A B P).enlarge
  simp only [Code.run,tick,fee,Nat.add_mul,Nat.mul_add]
  omega

theorem both_ok (h : Models a p K) (g : Models b q L) :
    Models (.both a b) (Combining p q) (K+L+100) := by
  intro x A B P
  apply (combined (h x) (g x) A B P).enlarge
  simp only [Code.run,tick,fee,wire,List.length_cons,List.length_append,Nat.add_mul,Nat.mul_add]
  omega

end Tempo.Stack
