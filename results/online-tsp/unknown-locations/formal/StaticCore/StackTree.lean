import StaticCore.Compiler

namespace OnlineRTSP.Stack
inductive Expr where
  | tip
  | node (a b : Expr)
  deriving DecidableEq, Repr

def pack : Expr → Bits
  | .tip => [false]
  | .node a b => true :: pack a ++ pack b

def weight (a : Expr) := (pack a).length

theorem weight_tip : weight .tip = 1 := rfl
theorem weight_node (a b : Expr) : weight (.node a b) = weight a+weight b+1 := by
  simp only [weight,pack,List.length_append,List.length_cons];omega

def forwardStack (rev : Bool) (x r b k y : Bits) : Store :=
  if rev then ⟨r,x,b,k,y⟩ else ⟨x,r,b,k,y⟩

def port (rev : Bool) := if rev then Reg.park else Reg.main

def mark (bit : Bool) := Code.seq (.put .buf bit) (.put .buf true)
def charge := Code.seq (.put .ctr true) (.put .ctr true)
def parse (rev : Bool) := Code.branch (port rev) .skip (mark false) (.seq (mark true) charge)
def scan (rev : Bool) := Code.loop .ctr (parse rev)

def save : Bits → Bits → Bits
  | [],b => b
  | x::xs,b => save xs (true::x::b)

theorem save_append (u v b : Bits) : save (u++v) b=save v (save u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, save, save, ih]

theorem head_zero (rev : Bool) (x r b k y : Bits) :
    Steps (parse rev) (forwardStack rev (false::x) r b k y) 3
      (forwardStack rev x r (true::false::b) k y) := by
  cases rev <;> exact .no (l:=x) rfl (.seq (.put _ _ _) (.put _ _ _))

theorem head_one (rev : Bool) (x r b k y : Bits) :
    Steps (parse rev) (forwardStack rev (true::x) r b k y) 5
      (forwardStack rev x r (true::true::b) (true::true::k) y) := by
  cases rev <;> exact .yes (l:=x) rfl
    (.seq (.seq (.put _ _ _) (.put _ _ _)) (.seq (.put _ _ _) (.put _ _ _)))

def scanCost : Expr → Nat
  | .tip => 4
  | .node a b => 6+scanCost a+scanCost b

theorem scanCost_le (a : Expr) : scanCost a ≤ 6 * weight a := by
  induction a with
  | tip => decide
  | node a b ia ib => rw [scanCost,weight_node];omega

theorem scan_prefix (rev : Bool) (u : Expr) (x r b k y : Bits) {n t}
    (tail : Steps (scan rev) (forwardStack rev x r (save (pack u) b) k y) n t) :
    Steps (scan rev) (forwardStack rev (pack u++x) r b (true::k) y) (scanCost u+n) t := by
  induction u generalizing x b k n with
  | tip =>
    rw [scanCost,show 4+n=3+n+1 by omega]
    have e : (forwardStack rev ([false]++x) r b (true::k) y).read .ctr=true::k := by cases rev <;> rfl
    have a := head_zero rev x r b k y
    rw [show forwardStack rev (false::x) r b k y =
       (forwardStack rev (false::x) r b (true::k) y).set k .ctr by cases rev <;> rfl] at a
    exact .more e a tail
  | node a z ia iz =>
    simp only [pack,List.cons_append,List.append_assoc,save,save_append] at tail ⊢
    have after := iz x (save (pack a) (true::true::b)) k tail
    have start := ia (pack z++x) (true::true::b) (true::k) after
    rw [scanCost,show 6+scanCost a+scanCost z+n =
       5+(scanCost a+(scanCost z+n))+1 by omega]
    have e : (forwardStack rev (true::(pack a++(pack z++x))) r b (true::k) y).read .ctr=true::k := by
      cases rev <;> rfl
    have f := head_one rev (pack a++(pack z++x)) r b k y
    rw [show forwardStack rev (true::(pack a++(pack z++x))) r b k y =
       (forwardStack rev (true::(pack a++(pack z++x))) r b (true::k) y).set k .ctr by cases rev <;> rfl] at f
    exact .more e f start

def readTree (rev : Bool) := Code.seq (.put .buf false) (.seq (.put .ctr false)
  (.seq (.put .ctr true) (scan rev)))

theorem scan_tree (rev : Bool) (u : Expr) (x r b k y : Bits) :
    Steps (readTree rev) (forwardStack rev (pack u++x) r b k y) (scanCost u+4)
      (forwardStack rev x r (save (pack u) (false::b)) k y) := by
  have z : Steps (scan rev) (forwardStack rev x r (save (pack u) (false::b)) (false::k) y)
    1 (forwardStack rev x r (save (pack u) (false::b)) k y) := by
    cases rev <;> exact .endZero (l:=k) rfl
  have start := scan_prefix rev u x r (false::b) (false::k) y z
  rw [show scanCost u+4=1+(1+(1+(scanCost u+1))) by omega]
  cases rev <;> exact .seq (.put _ _ _) (.seq (.put _ _ _) (.seq (.put _ _ _) start))

end OnlineRTSP.Stack
