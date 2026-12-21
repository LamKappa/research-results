import Word3.Directory

/-! Query and allocation on a binary directory. Register 0 is a base,
1 is the largest allocated ID, 2 is the key, 3 the remaining key length
and 4 the current node ID. Registers 8 through 15 are scratch. -/
namespace Word3.Trie
open Ram

def tmp : Temp := ⟨8,16⟩
def num (n : Nat) := Term.constant (n:Int)
def up := Term.op .add (.reg 1) (num 1)
def address (pos bit : Term) :=
  Term.op .add (.op .add (.reg 0) (.op .mul (num 3) pos)) bit

def jump := address (.reg 4) (.op .mod (.reg 2) (num 2))
def fresh (i : Nat) := address up (num i)
def reset (i : Nat) := tmp.store (fresh i) (num 0)

def expand := Code.seq (tmp.store jump up) (.seq (reset 0) (.seq (reset 1)
    (.seq (reset 2) (tmp.assign 1 up))))
def check (insert : Bool) :=
  if insert then tmp.whenZero (.mem jump) expand .skip else Code.skip
def advance := Code.seq (tmp.assign 4 (.mem jump))
    (tmp.assign 2 (.op .div (.reg 2) (num 2)))
def body (insert : Bool) := Code.seq (check insert) advance
def query (insert : Bool) := Code.seq (tmp.assign 4 (num 1)) (tmp.down 3 (.reg 3) (body insert))
def fetch := tmp.assign 5 (.mem (address (.reg 4) (num 2)))
def write := tmp.store (address (.reg 4) (num 2)) (.reg 5)

def enough (D : Device) (B N : Nat) := 16 ≤ B ∧ past B N ≤ D.words ∧ D.words ≤ D.limit

structure Header (B : Nat) (t : Directory) (x p : Nat) (m : Store) : Prop where
  base : m 0 = (B:Int)
  top : m 1 = (t.top:Int)
  key : m 2 = (x:Int)
  node : m 4 = (t.ptr p:Int)

variable {D : Device} {B N x p i : Nat} {t : Directory} {m n : Store}

theorem Header.change (h : Header B t x p m) (e : ∀ i < 5,n i = m i) :
    Header B t x p n :=
  ⟨(e _ (by decide)).trans h.base,(e _ (by decide)).trans h.top,
   (e _ (by decide)).trans h.key,(e _ (by decide)).trans h.node⟩

theorem enough.slot (h : enough D B N) (q : Nat) (hq : q ≤ N) (hi : i < 3) :
    edge B q i < D.words := by
  obtain ⟨_,h0,_⟩ := h
  unfold past edge at *
  omega

theorem enough.lower (h : enough D B N) (q i : Nat) : 16 ≤ edge B q i := by
  have := h.1
  unfold edge
  omega

theorem enough.widen {M : Nat} (h : enough D B N) (hm : M ≤ N) : enough D B M := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨a,by unfold past edge at *;omega,c⟩

def Good (D : Device) (m : Store) (e : Term) (i : Nat) :=
  e.Ready D m 8 16 ∧ e.val D.input m = (i:Int)

theorem next_good (h : Header B t x p m) (ok : enough D B (t.top+1)) :
    Good D m up (t.top+1) := by
  obtain ⟨b,a,w⟩ := ok
  unfold past edge at a
  simp [Good, up,num,Term.Ready,Term.val,Term.External,Op.eval,h.top]
  omega

theorem fresh_good (h : Header B t x p m) (ok : enough D B (t.top+1)) (hi : i < 3) :
    Good D m (fresh i) (edge B (t.top+1) i) := by
  obtain ⟨b,a,w⟩ := ok
  unfold past edge at a
  simp [Good, fresh,address,up,num,Term.Ready,Term.val,Term.External,Op.eval,h.top,h.base,edge]
  omega

theorem jump_good (h : Header B t x p m) (ok : enough D B t.top) (hx : x ≤ D.limit) :
    Good D m jump (edge B (t.ptr p) (x%2)) := by
  have := t.bound p
  obtain ⟨b,a,w⟩ := ok
  unfold past edge at a
  simp [Good, jump,address,num,Term.Ready,Term.val,Term.External,Op.eval,h.node,h.key,h.base,edge]
  omega

end Word3.Trie
