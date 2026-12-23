import StaticCore.StackTree
namespace OnlineRTSP.Stack

inductive Sink where
  | main | park | both | drop

def writeTo (x r : Bits) (u : Bits) (b k y : Bits) : Sink → Store
  | .main => ⟨u++x,r,b,k,y⟩
  | .park => ⟨x,u++r,b,k,y⟩
  | .both => ⟨u++x,u++r,b,k,y⟩
  | .drop => ⟨x,r,b,k,y⟩

def writeOne (s : Sink) (d : Bool) : Code :=
  match s with
  | .main => .put .main d
  | .park => .put .park d
  | .both => .seq (.put .main d) (.put .park d)
  | .drop => .skip

def price : Sink → Nat
  | .both => 2
  | .drop => 0
  | _ => 1

def sendHead (s : Sink) := Code.branch .buf .skip (writeOne s false) (writeOne s true)
def rewind (s : Sink) := Code.loop .buf (sendHead s)

theorem send_bit (s : Sink) (x r b k y : Bits) (d : Bool) :
    Steps (sendHead s) ⟨x,r,d::b,k,y⟩ (price s+1) (writeTo x r [d] b k y s) := by
  cases d
  · apply Steps.no (l:=b) rfl
    cases s
    · exact .put _ .main false
    · exact .put _ .park false
    · exact .seq (.put _ .main false) (.put _ .park false)
    · exact .skip _
  · apply Steps.yes (l:=b) rfl
    cases s
    · exact .put _ .main true
    · exact .put _ .park true
    · exact .seq (.put _ .main true) (.put _ .park true)
    · exact .skip _

theorem pop_prefix (s : Sink) (x r u b k y : Bits) {n t}
    (tail : Steps (rewind s) (writeTo x r u b k y s) n t) :
    Steps (rewind s) ⟨x,r,save u b,k,y⟩ ((price s+2)*u.length+n) t := by
  induction u generalizing n x r b with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add];cases s <;> exact tail
  | cons d l ih =>
    rw [save,List.length_cons,Nat.mul_succ]
    let z := writeTo x r l (true::d::b) k y s
    have join : Steps (rewind s) z (price s+1+n+1) t := by
      have top : z.read .buf=true::d::b := by cases s <;> rfl
      have push : Steps (sendHead s) (z.set (d::b) .buf) (price s+1)
          (writeTo x r (d::l) b k y s) := by
        have h := send_bit s z.x z.r b k y d
        cases s <;> exact h
      exact .more top push tail
    rw [show (price s+2)*l.length+(price s+2)+n=
        (price s+2)*l.length+(price s+1+n+1) by omega]
    exact ih x r (true::d::b) join

theorem rewind_exact (s : Sink) (x r u b k y : Bits) :
    Steps (rewind s) ⟨x,r,save u (false::b),k,y⟩ ((price s+2)*u.length+1)
      (writeTo x r u b k y s) := by
  apply pop_prefix
  cases s <;> exact .endZero (l:=b) rfl

def transfer (rev : Bool) (s : Sink) := Code.seq (readTree rev) (rewind s)
def ticks (s : Sink) (u : Expr) := scanCost u+4+((price s+2)*weight u+1)

theorem ticks_le (s : Sink) (u : Expr) : ticks s u ≤ 10*weight u + 5 := by
  have := scanCost_le u
  have z : price s+2 ≤ 4 := by cases s <;> decide
  have := Nat.mul_le_mul_right (weight u) z
  unfold ticks;omega

theorem transfer_main (s : Sink) (u : Expr) (x r b k y : Bits) :
    Steps (transfer false s) ⟨pack u++x,r,b,k,y⟩ (ticks s u)
      (writeTo x r (pack u) b k y s) :=
  .seq (scan_tree false u x r b k y) (rewind_exact s x r (pack u) b k y)

theorem transfer_park (s : Sink) (u : Expr) (x r b k y : Bits) :
    Steps (transfer true s) ⟨x,pack u++r,b,k,y⟩ (ticks s u)
      (writeTo x r (pack u) b k y s) :=
  .seq (scan_tree true u r x b k y) (rewind_exact s x r (pack u) b k y)

end OnlineRTSP.Stack
