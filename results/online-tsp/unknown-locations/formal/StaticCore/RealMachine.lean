import StaticCore.Assembler
namespace OnlineRTSP.Stack

def pc (rom : List Jump) (n : Nat) : Fin (rom.length+1) :=
  ⟨min n rom.length,by omega⟩

def runIns (rom : List Jump) : Option Jump → Ins 5 (rom.length+1)
  | none => .stop
  | some (.push i b k) => .push i.toFin b (pc rom k)
  | some (.pop i u v w) => .pop i.toFin (pc rom u) (pc rom v) (pc rom w)

def machine (rom : List Jump) : Machine where
  nr := 5
  nq := rom.length+1
  entry := pc rom 0
  input := Reg.main.toFin
  output := Reg.out.toFin
  disjoint := by decide
  code := fun i => runIns rom rom[i.val]?

def config (rom : List Jump) (n : Nat) (s : Store) : Config (machine rom) :=
  ⟨pc rom n,s.tape⟩

def Loaded (rom : List Jump) (s : Nat) (m : List Jump) :=
  ∀ j item, m[j]?=some item → rom[s+j]?=some item

variable {rom t u : List Jump} {s k e a b n : Nat} {r : Reg} {x : Bool} {old : Store} {l : Bits}
    {i : Jump}

theorem Loaded.first (h : Loaded rom s (i::t)) : rom[s]?=some i := by
  have b := h 0 i rfl;exact b

theorem Loaded.tail (h : Loaded rom s (i::t)) : Loaded rom (s+1) t := by
  intro j node hit
  rw [show s+1+j=s+(j+1) by omega]
  exact h (j+1) node hit

theorem Loaded.left (h : Loaded rom s (t++u)) : Loaded rom s t := by
  intro j node hit
  apply h
  have m : j<t.length := (List.getElem?_eq_some_iff.mp hit).1
  rw [List.getElem?_append_left m,hit]

theorem Loaded.right (h : Loaded rom s (t++u)) : Loaded rom (s+t.length) u := by
  intro j node hit
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega : t.length ≤ t.length+j)]
  rwa [Nat.add_sub_cancel_left]

theorem address (h : rom[s]?=some i) : rom[(pc rom s).val]?=some i := by
  have lo : s < rom.length := (List.getElem?_eq_some_iff.mp h).1
  rw [pc]
  change rom[min s rom.length]?=_
  rwa [Nat.min_eq_left (by omega)]

theorem step_push (h : rom[s]?=some (.push r x k)) (old : Store) :
    (machine rom).step (config rom s old)=
      some (config rom k (old.set (x::old.read r) r)) := by
  have op : (machine rom).code (config rom s old).pc = .push r.toFin x (pc rom k) := by
    change runIns rom rom[(pc rom s).val]?=_
    rw [address h];rfl
  have t : old.tape r.toFin=old.read r := by rw [Store.tape,forward]
  rw [Machine.step,op]
  simp only [config]
  rw [←store_exact]
  have e : (fun i : Fin 5 => if i=r.toFin then x::old.tape i else old.tape i) =
      (fun i : Fin 5 => if i=r.toFin then x::old.read r else old.tape i) := by
    funext i
    split
    · subst i;rw [t]
    · rfl
  congr 2

def takeIns (s : Store) (r : Reg) (e a b : Nat) :=
  match s.read r with
  | [] => (e,s)
  | hd::tl => (if hd then b else a,s.set tl r)

theorem step_take (h : rom[s]?=some (.pop r e a b)) (old : Store) :
    (machine rom).step (config rom s old) =
    some (config rom (takeIns old r e a b).1 (takeIns old r e a b).2) := by
  have op : (machine rom).code (config rom s old).pc =
      .pop r.toFin (pc rom e) (pc rom a) (pc rom b) := by
    change runIns rom rom[(pc rom s).val]?=_
    rw [address h];rfl
  have t : old.tape r.toFin=old.read r := by rw [Store.tape,forward]
  rw [Machine.step,op]
  simp only [config,t,takeIns]
  cases old.read r with
  | nil => rfl
  | cons hd tl =>
    have q := store_exact old tl r
    cases hd
    · change some (⟨pc rom a,fun i : Fin 5 => if i=r.toFin then tl else old.tape i⟩ :
        Config (machine rom))=some ⟨pc rom a,(old.set tl r).tape⟩
      rw [q]
    · change some (⟨pc rom b,fun i : Fin 5 => if i=r.toFin then tl else old.tape i⟩ :
        Config (machine rom))=some ⟨pc rom b,(old.set tl r).tape⟩
      rw [q]

theorem finish (rom : List Jump) (t : Store) :
    (machine rom).step (config rom rom.length t)=none := by
  simp only [machine,Machine.step,config,pc,Nat.min_self,List.getElem?_eq_none (by omega : rom.length ≤ rom.length),runIns]

end OnlineRTSP.Stack
