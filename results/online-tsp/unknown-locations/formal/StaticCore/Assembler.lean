import StaticCore.Machines

namespace OnlineRTSP.Stack
inductive Reg where
  | main | park | buf | ctr | out
  deriving DecidableEq

def Reg.toFin : Reg → Fin 5
  | .main => 0
  | .park => 1
  | .buf => 2
  | .ctr => 3
  | .out => 4

def decode (i : Fin 5) := match i.val with
  | 0 => Reg.main
  | 1 => Reg.park
  | 2 => Reg.buf
  | 3 => Reg.ctr
  | _ => Reg.out

theorem forward (r : Reg) : decode r.toFin=r := by cases r <;> rfl
theorem reverse (i : Fin 5) : (decode i).toFin=i := by
  have bounds : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  apply Fin.ext
  rcases bounds with a|a|a|a|a <;> simp only [decode,a] <;> rfl

structure Store where
  x : Bits
  r : Bits
  b : Bits
  k : Bits
  y : Bits

def Store.read (s : Store) : Reg → Bits
  | .main => s.x
  | .park => s.r
  | .buf => s.b
  | .ctr => s.k
  | .out => s.y

def Store.set (s : Store) (bits : Bits) : Reg → Store
  | .main => {s with x:=bits}
  | .park => {s with r:=bits}
  | .buf => {s with b:=bits}
  | .ctr => {s with k:=bits}
  | .out => {s with y:=bits}

def Store.tape (s : Store) (i : Fin 5) := s.read (decode i)

theorem store_exact (s : Store) (v : Bits) (r : Reg) :
    (fun i => if i=r.toFin then v else s.tape i) = (s.set v r).tape := by
  funext i
  rw [←reverse i]
  simp only [Store.tape,forward]
  generalize decode i=j
  cases r <;> cases j <;> rfl

inductive Code where
  | skip
  | put (reg : Reg) (b : Bool)
  | branch (reg : Reg) (empty no yes : Code)
  | seq (first second : Code)
  | loop (reg : Reg) (body : Code)

inductive Steps : Code → Store → Nat → Store → Prop where
  | skip (s : Store) : Steps .skip s 0 s
  | put (s : Store) (r : Reg) (b : Bool) :
    Steps (.put r b) s 1 (s.set (b::s.read r) r)
  | seq {a b s t u n m} (f : Steps a s n t) (g : Steps b t m u) :
    Steps (.seq a b) s (n+m) u
  | empty {r x y z} {s : Store} {t n} (h : s.read r=[]) (p : Steps x s n t) :
    Steps (.branch r x y z) s (n+1) t
  | no {r x y z} {s : Store} {t n l} (h : s.read r=false::l) (p : Steps y (s.set l r) n t) :
    Steps (.branch r x y z) s (n+1) t
  | yes {r x y z} {s : Store} {t n l} (h : s.read r=true::l) (p : Steps z (s.set l r) n t) :
    Steps (.branch r x y z) s (n+1) t
  | endEmpty {r body} {s : Store} (h : s.read r=[]) : Steps (.loop r body) s 1 s
  | endZero {r body} {s : Store} {l} (h : s.read r=false::l) : Steps (.loop r body) s 1 (s.set l r)
  | more {r body} {s : Store} {t u n m l} (h : s.read r=true::l)
      (run : Steps body (s.set l r) n t) (next : Steps (.loop r body) t m u) :
    Steps (.loop r body) s (n+m+1) u

inductive Jump where
  | push (reg : Reg) (bit : Bool) (next : Nat)
  | pop (reg : Reg) (empty no yes : Nat)

def size : Code → Nat
  | .skip => 0
  | .put .. => 1
  | .seq a b => size a + size b
  | .branch _ a b c => 1+size a+size b+size c
  | .loop _ body => 1+size body

def startAt (p : Code) (s k : Nat) := if size p = 0 then k else s

def assemble : Code → Nat → Nat → List Jump
  | .skip,_,_ => []
  | .put r b,_,k => [.push r b k]
  | .seq a b,s,k =>
    assemble a s (startAt b (s+size a) k) ++ assemble b (s+size a) k
  | .branch r a b c,s,k =>
    let t := s+1
    let u := t+size a
    let v := u+size b
    .pop r (startAt a t k) (startAt b u k) (startAt c v k) ::
      (assemble a t k ++ assemble b u k ++ assemble c v k)
  | .loop r body,s,k =>
    .pop r k k (startAt body (s+1) s) :: assemble body (s+1) s

theorem assembled_size (p : Code) (s k : Nat) : (assemble p s k).length=size p := by
  induction p generalizing s k with
  | skip | put => rfl
  | seq a b ia ib => rw [assemble,List.length_append,ia,ib,size]
  | branch _ a b c ia ib ic =>
    simp only [assemble,List.length_cons,List.length_append,ia,ib,ic,size];omega
  | loop _ body ih => rw [assemble,List.length_cons,ih,size];omega

theorem start_seq (a b : Code) (s k : Nat) :
    startAt (.seq a b) s k = startAt a s (startAt b (s+size a) k) := by
  unfold startAt;rw [size];grind

end OnlineRTSP.Stack
