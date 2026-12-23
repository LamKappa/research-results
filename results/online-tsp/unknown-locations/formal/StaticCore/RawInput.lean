import StaticCore.StackFold
namespace OnlineRTSP.Stack

def bitsTree (x : Bits) := chain (x.map bit)
theorem tree_nil : bitsTree []=.tip := rfl
theorem tree_cons (u : Bool) (t : Bits) : bitsTree (u::t)=.node (bit u) (bitsTree t) := rfl

theorem tree_width (x : Bits) : x.length+1 ≤ weight (bitsTree x) ∧ weight (bitsTree x) ≤ 4*x.length+1 := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [tree_cons,weight_node,List.length_cons]
    have := weight_bit b
    omega

def rawRead := Code.loop .ctr (.branch .main .skip
  (.seq (mark false) (.put .ctr true)) (.seq (mark true) (.put .ctr true)))

theorem raw_read (x b : Bits) :
    Steps rawRead ⟨x,[],b,[true],[]⟩ (5*x.length+3) ⟨[],[],save x b,[],[]⟩ := by
  induction x generalizing b with
  | nil => exact .more (l:=[]) (n:=1) (m:=1) rfl (.empty rfl (.skip _)) (.endEmpty rfl)
  | cons u x ih =>
    rw [List.length_cons,show 5*(x.length+1)+3=4+(5*x.length+3)+1 by omega,save]
    cases u
    · exact .more (l:=[]) rfl (.no (l:=x) rfl (.seq
      (.seq (.put _ _ _) (.put _ _ _)) (.put _ _ _))) (ih _)
    · exact .more (l:=[]) rfl (.yes (l:=x) rfl (.seq
      (.seq (.put _ _ _) (.put _ _ _)) (.put _ _ _))) (ih _)

def unpackBit (out : Bool) (u : Bool) : Code :=
  if out then .put .out u else pushList (true :: pack (bit u))
def unwind (out : Bool) := Code.loop .buf
  (.branch .buf .skip (unpackBit out false) (unpackBit out true))

def place (out : Bool) (x y : Bits) (u : Bool) : Store :=
  if out then ⟨x,[],[],[],u::y⟩ else ⟨true::(pack (bit u)++x),[],[],[],y⟩

def widthOne (out : Bool) (u : Bool) := if out then 1 else weight (bit u)+1

def putRaw (out : Bool) (t x y b : Bits) :=
  if out then Store.mk x [] b [] (t++y)
  else ⟨pack (bitsTree t)++x,[],b,[],y⟩

theorem write_raw (out : Bool) (x y b : Bits) (u : Bool) :
    Steps (unpackBit out u) ⟨x,[],b,[],y⟩ (widthOne out u)
      {place out x y u with b:=b} := by
  cases out
  · exact push_ok (true::pack (bit u)) x [] b [] y
  · exact .put _ .out u

def unwindTime (out : Bool) : Bits → Nat
  | [] => 1
  | u::us => unwindTime out us + (widthOne out u+1)+1

theorem unwind_bound (out : Bool) (l : Bits) : unwindTime out l ≤ 6*l.length + 1 := by
  induction l with
  | nil => rw [unwindTime];decide
  | cons u l ih =>
    rw [unwindTime,List.length_cons]
    have h : widthOne out u ≤ 4 := by cases out <;> cases u <;> decide
    omega

theorem unwind_prefix (out : Bool) (l t b : Bits) {n s}
    (tail : Steps (unwind out) (putRaw out (l++t) [] [] b) n s) :
    Steps (unwind out) (putRaw out t [] [] (save l b)) (unwindTime out l-1+n) s := by
  induction l generalizing t b n with
  | nil =>
    rw [unwindTime, Nat.sub_self,Nat.zero_add];exact tail
  | cons u us ih =>
    rw [save,unwindTime]
    let z := putRaw out (us++t) [] [] (true::u::b)
    have q : z.read .buf=true::u::b := by cases out <;> rfl
    have w : Steps (unpackBit out u) (z.set b .buf) (widthOne out u)
        (putRaw out (u::us++t) [] [] b) := by
      have p := write_raw out z.x z.y b u
      cases out
      · simp only [z,putRaw,Bool.false_eq_true,ite_false,place,List.cons_append,tree_cons,pack,
                   List.append_assoc] at p ⊢
        exact p
      · exact p
    have next : Steps (unwind out) z (widthOne out u+1+n+1) s := by
      apply Steps.more q _ tail
      cases u
      · apply Steps.no (l:=b)
        · cases out <;> rfl
        · cases out <;> exact w
      · apply Steps.yes (l:=b)
        · cases out <;> rfl
        · cases out <;> exact w
    have m : 1 ≤ unwindTime out us := by cases us <;> rw [unwindTime] <;> omega
    rw [show unwindTime out us+(widthOne out u+1)+1-1+n=
        unwindTime out us-1+(widthOne out u+1+n+1) by omega]
    exact ih t (true::u::b) next

theorem unwind_full (out : Bool) (l : Bits) :
    Steps (unwind out) (putRaw out [] [] [] (save l [false])) (unwindTime out l)
      (putRaw out l [] [] []) := by
  have t : Steps (unwind out) (putRaw out (l++[]) [] [] [false]) 1 (putRaw out l [] [] []) := by
    rw [List.append_nil]
    cases out <;> exact .endZero (l:=[]) rfl
  have m := unwind_prefix out l [] [false] t
  rw [Nat.sub_add_cancel (show 1 ≤ unwindTime out l by cases l <;> rw [unwindTime] <;> omega)] at m
  exact m

def initial := Code.seq (.put .buf false) (.seq (.put .ctr true)
  (.seq rawRead (.seq (.put .main false) (unwind false))))

def clean (x : Bits) : Store := ⟨pack (bitsTree x),[],[],[],[]⟩

theorem load_raw (l : Bits) :
    Steps initial (initStore l) (1+(1+(5*l.length+3+(1+unwindTime false l)))) (clean l) := by
  have m := unwind_full false l
  simp only [putRaw,Bool.false_eq_true,ite_false,List.append_nil] at m
  exact .seq (.put _ _ _) (.seq (.put _ _ _) (.seq (raw_read l [false]) (.seq (.put _ _ _) m)))

end OnlineRTSP.Stack
