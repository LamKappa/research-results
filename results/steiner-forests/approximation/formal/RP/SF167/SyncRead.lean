import RP.SF167.SyncResults
namespace Tempo.Joint.Arithmetic
open QCode

/-- The tag is recovered by comparison with the possible widths of
this word. There is no use of numerator extraction in this interpreter. -/
def width (h : ℚ) (n : ℕ) :=
  ((List.range (n+1)).find? (fun k : ℕ => decide ((k:ℚ)=h))).getD 0

def split : Word → Word × Word
  | [] => ([],[])
  | h::w => (w.take (width h w.length),w.drop (width h w.length))

theorem width_ok {k n : ℕ} (h : k≤n) : width k n = k := by
  let f := fun j : ℕ => decide ((j:ℚ)=(k:ℚ))
  have he : ((List.range (n+1)).find? f).isSome=true :=
    List.find?_isSome.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le h),decide_eq_true rfl⟩
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp he
  have hx := List.find?_some ha
  have hh : (a:ℚ)=k := of_decide_eq_true hx
  change ((List.range (n+1)).find? f).getD 0=_
  rw [ha]; exact (Nat.cast_injective (R:=ℚ) hh)

@[simp] theorem split_ok (a b : Word) : split (pair a b)=(a,b) := by
  simp only [pair,QCode.link,split,List.length_append,
    width_ok (Nat.le_add_right _ _),List.take_left,List.drop_left]

def op : Op → Word → Word
  | .copy,w => w
  | .literal u,_ => u
  | .head,w => [w.headD 0]
  | .tail,w => w.tail
  | .size,w => [w.length]
  | .empty,w => flag (w=[])
  | .firstField,w => (split w).1
  | .nextField,w => (split w).2
  | .cat,w => (split w).1 ++ (split w).2
  | .lex,w => flag ((split w).1 ≤ (split w).2)
  | .add,w => [((split w).1).headD 0 + ((split w).2).headD 0]
  | .sub,w => [((split w).1).headD 0 - ((split w).2).headD 0]
  | .mul,w => [((split w).1).headD 0 * ((split w).2).headD 0]
  | .div,w => [((split w).1).headD 0 / ((split w).2).headD 0]
  | .floor,_ => []

theorem eligible {p : Op} {x : Word} (e : Eligible p x) : op p x=p.effect x := by
  cases p <;> first
  | rfl
  | exact False.elim e
  | (change Delimited x at e
     rcases e with rfl|⟨a,b,rfl⟩
     · rfl
     · simp only [op,Op.effect,split_ok,first_pair,rest_pair])

def walkData (step : Word → Word) (env init : Word) : ℕ → Word → Word
  | 0,_ => init
  | n+1,w => if w=[] then init else
    step (ask env (split w).1 (walkData step env init n (split w).2))

def eval : Program → Word → Word
  | .atom a,x => op a x
  | .seq a b,x => eval b (eval a x)
  | .fork a b,x => pair (eval a x) (eval b x)
  | .branch t a b,x => if eval t x=[1] then eval a x else eval b x
  | .walk a,x =>
    let v := split x
    let l := split v.2
    walkData (eval a) v.1 l.1 l.2.length l.2

def Along (p : Program) (x y : Word) :=
  eval p x=y ∧
  match p with
  | .walk a =>
    let v := split x
    let l := split v.2
    ∀ n,l.2.length ≤ n → walkData (eval a) v.1 l.1 n l.2=y
  | _ => True

variable {p : Program} {env init x y : Word} {t : Record}
theorem alongWalk (h : ∀ n,x.length≤n → walkData (eval p) env init n x=y) :
    Along (.walk p) (ask env init x) y := by
  simp only [Along,eval,ask,split_ok]
  exact ⟨h _ le_rfl,h⟩

theorem computes (h : Trace p x y t) : Along p x y := by
  induction h with
  | op e => exact ⟨eligible e,trivial⟩
  | seq _ _ ia ib => simp only [Along,eval,ia.1,ib.1,and_true]
  | fork _ _ ia ib => simp only [Along,eval,ia.1,ib.1,and_true]
  | yes _ _ ia ib => simp only [Along,eval,ia.1,ib.1,ite_true,and_true]
  | no _ _ ia ib =>
    have e : ([0]:Word)≠[1] := by simp
    simp only [Along,eval,ia.1,ib.1,ite_eq_right e,and_true]
  | nil =>
    apply alongWalk
    intro n _
    cases n <;> rfl
  | @more p env b l a y z u v _ _ ih hstep =>
    apply alongWalk
    have hf := ih.2
    simp only [ask,split_ok] at hf
    intro n hn
    have he : l.length+1≤n := by simp only [pair,QCode.link,List.length_cons,List.length_append] at hn;omega
    cases n with
    | zero => omega
    | succ n =>
      rw [walkData,ite_eq_right (by simp [pair,QCode.link]),split_ok]
      exact (congrArg (fun t => eval p (ask env a t)) (hf n (by omega))).trans hstep.1
end Tempo.Joint.Arithmetic
