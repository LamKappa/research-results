import StaticCore.RealMachine
namespace OnlineRTSP.Stack

variable {rom : List Jump} {s e a b : Nat} {r : Reg} {old : Store} {l : Bits}

theorem take_nil (h : rom[s]?=some (.pop r e a b)) (q : old.read r=[]) :
    (machine rom).step (config rom s old) = some (config rom e old) := by
  rw [step_take h,takeIns,q]

theorem take_no (h : rom[s]?=some (.pop r e a b)) (q : old.read r=false::l) :
    (machine rom).step (config rom s old) = some (config rom a (old.set l r)) := by
  rw [step_take h,takeIns,q];rfl

theorem take_yes (h : rom[s]?=some (.pop r e a b)) (q : old.read r=true::l) :
    (machine rom).step (config rom s old) = some (config rom b (old.set l r)) := by
  rw [step_take h,takeIns,q];rfl

theorem branch_start (r : Reg) (x y z : Code) (i j : Nat) :
    startAt (.branch r x y z) i j=i := by
  rw [startAt,size,ite_eq_right (by omega)]

theorem loop_start (r : Reg) (x : Code) (i j : Nat) :
    startAt (.loop r x) i j=i := by
  rw [startAt,size,ite_eq_right (by omega)]

theorem sound {p s c t} (h : Steps p s c t) (rom : List Jump) {addr cont n : Nat}
    {final : Config (machine rom)}
    (fit : Loaded rom addr (assemble p addr cont))
    (tail : (machine rom).Runs (config rom cont t) n final) :
    (machine rom).Runs (config rom (startAt p addr cont) s) (c+n) final := by
  induction h generalizing addr cont n with
  | skip => rw [Nat.zero_add];exact tail
  | put z r x =>
    rw [Nat.add_comm]
    exact .next (step_push fit.first z) tail
  | seq _ _ f g =>
    rw [start_seq,Nat.add_assoc]
    rw [assemble] at fit
    have r := fit.right
    rw [assembled_size] at r
    exact f fit.left (g r tail)
  | empty q _ ih =>
    rw [branch_start,Nat.add_right_comm]
    rw [assemble] at fit
    exact .next (take_nil fit.first q) (ih fit.tail.left.left tail)
  | no q _ ih =>
    rw [branch_start,Nat.add_right_comm]
    rw [assemble] at fit
    have r := fit.tail.left.right
    rw [assembled_size] at r
    exact .next (take_no fit.first q) (ih r tail)
  | yes q _ ih =>
    rw [branch_start,Nat.add_right_comm]
    rw [assemble] at fit
    have r := fit.tail.right
    rw [List.length_append,assembled_size,assembled_size,←Nat.add_assoc] at r
    exact .next (take_yes fit.first q) (ih r tail)
  | endEmpty q =>
    rw [loop_start,Nat.add_comm]
    rw [assemble] at fit
    exact .next (take_nil fit.first q) tail
  | endZero q =>
    rw [loop_start,Nat.add_comm]
    rw [assemble] at fit
    exact .next (take_no fit.first q) tail
  | more q _ _ f g =>
    have next := g fit tail
    rw [loop_start] at next
    rw [loop_start,Nat.add_right_comm, Nat.add_assoc _ _ n]
    rw [assemble] at fit
    exact .next (take_yes fit.first q) (f fit.tail next)

def initStore (input : Bits) : Store := ⟨input,[],[],[],[]⟩

theorem init_eq (rom : List Jump) (x : Bits) :
    (machine rom).init x=config rom 0 (initStore x) := by
  have h : (fun i : Fin 5 => if i=Reg.main.toFin then x else [])=(initStore x).tape := by
    funext i
    rw [←reverse i]
    generalize decode i=j
    cases j <;> rfl
  exact congrArg (fun t => Config.mk (m:=machine rom) (pc rom 0) t) h

def emit (p : Code) := machine (assemble p 0 (size p))

theorem emit_sends {p x c t} (h : Steps p (initStore x) c t) :
    (emit p).Sends x (c+1) t.y := by
  let tape := assemble p 0 (size p)
  have fit : Loaded tape 0 (assemble p 0 (size p)) := by
    intro j item hit;rw [Nat.zero_add];exact hit
  have f := finish tape t
  have len : tape.length=size p := assembled_size p _ _
  rw [len] at f
  have r := sound h tape fit (.done f)
  have a : startAt p 0 (size p)=0 := by unfold startAt;split <;> simp_all only
  rw [a,←init_eq] at r
  exact ⟨_,r,rfl⟩
end OnlineRTSP.Stack
