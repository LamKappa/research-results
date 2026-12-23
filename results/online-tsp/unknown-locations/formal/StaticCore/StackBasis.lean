import StaticCore.TransferBits
namespace OnlineRTSP.Stack

def Trans (p : Code) (u v : Expr) (ticks : Nat) : Prop :=
  ∀ x r b k y, Steps p ⟨pack u++x,r,b,k,y⟩ ticks ⟨pack v++x,r,b,k,y⟩

variable {a d : Code} {u v w : Expr} {n m : Nat}

theorem Trans.seq (f : Trans a u v n) (g : Trans d v w m) :
    Trans (.seq a d) u w (n+m) := fun x r b k y => .seq (f x r b k y) (g x r b k y)

def pushList : Bits → Code
  | [] => .skip
  | a::as => .seq (pushList as) (.put .main a)

theorem push_ok (u x r b k y : Bits) :
    Steps (pushList u) ⟨x,r,b,k,y⟩ u.length ⟨u++x,r,b,k,y⟩ := by
  induction u with
  | nil => exact .skip _
  | cons bit as ih => exact .seq ih (.put _ .main bit)

def constant (e : Expr) := Code.seq (transfer false .drop) (pushList (pack e))

theorem trans_const (u v : Expr) : Trans (constant v) u v (ticks .drop u+weight v) := by
  intro x r b k y
  exact .seq (transfer_main .drop u x r b k y) (push_ok _ _ _ _ _ _)

def fork (f g : Code) := Code.seq (transfer false .both)
  (.seq g (.seq (transfer true .main) (.seq f (.put .main true))))

theorem Trans.forked (f : Trans a u v n) (g : Trans d u w m) :
    Trans (fork a d) u (.node v w) (ticks .both u+(m+(ticks .main u+(n+1)))) := by
  intro x r b k y
  simp only [pack,List.cons_append,List.append_assoc]
  exact .seq (transfer_main .both u x r b k y) (.seq (g x (pack u++r) b k y)
    (.seq (transfer_park .main u (pack w++x) r b k y) (.seq (f (pack w++x) r b k y) (.put _ .main true))))

def right := Code.branch .main .skip .skip (transfer false .drop)
def left := Code.branch .main .skip .skip
  (.seq (transfer false .park) (.seq (transfer false .drop) (transfer true .main)))

theorem trans_right (u v : Expr) : Trans right (.node u v) v (ticks .drop u+1) := by
  intro x r b k y
  simp only [pack,List.cons_append,List.append_assoc]
  exact .yes (l:=pack u++(pack v++x)) rfl (transfer_main .drop u (pack v++x) r b k y)

theorem trans_left (u v : Expr) :
    Trans left (.node u v) u (ticks .park u+(ticks .drop v + ticks .main u)+1) := by
  intro x r b k y
  simp only [pack,List.cons_append,List.append_assoc]
  exact .yes (l:=pack u++(pack v++x)) rfl (.seq (transfer_main .park u (pack v++x) r b k y)
    (.seq (transfer_main .drop v x (pack u++r) b k y) (transfer_park .main u x r b k y)))

def onTop (test no yes : Code) := Code.seq (transfer false .both)
  (.seq test (.branch .main .skip (.seq (transfer true .main) no)
     (.seq (transfer false .drop) (.seq (transfer false .drop) (.seq (transfer true .main) yes)))))

theorem Trans.falseCase {q : Code} (f : Trans q u .tip n) (g : Trans a u v m) (h : Code) :
    Trans (onTop q a h) u v (ticks .both u+(n+(ticks .main u+m+1))) := by
  intro x r b k y
  exact .seq (transfer_main .both u x r b k y) (.seq (f x (pack u++r) b k y)
    (.no (l:=x) rfl (.seq (transfer_park .main u x r b k y) (g x r b k y))))

theorem Trans.trueCase {q : Code} {j : Expr} (f : Trans q u (.node w j) n)
    (g : Trans a u v m) (h : Code) :
    Trans (onTop q h a) u v (ticks .both u+(n+
      (ticks .drop w+(ticks .drop j+(ticks .main u+m))+1))) := by
  intro x r b k y
  have f' := f x (pack u++r) b k y
  simp only [pack,List.cons_append,List.append_assoc] at f'
  exact .seq (transfer_main .both u x r b k y) (.seq f'
    (.yes (l:=pack w++(pack j++x)) rfl
      (.seq (transfer_main .drop w (pack j++x) (pack u++r) b k y)
      (.seq (transfer_main .drop j x (pack u++r) b k y)
      (.seq (transfer_park .main u x r b k y) (g x r b k y))))))

end OnlineRTSP.Stack
