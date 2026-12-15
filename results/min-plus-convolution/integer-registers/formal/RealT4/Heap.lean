import RealT4.RAM

/-!
A concrete immutable RAM store. Addresses are allocated consecutively. A cell
contains at most two prior addresses or one scalar. Data is the *unfolding* of
a value. Constructing a link uses the argument pointers.
-/
namespace RealT4.Machine

inductive Cell where
  | nat : ℕ → Cell
  | int : ℤ → Cell
  | real : ℝ → Cell
  | flag : Bool → Cell
  | nil : Cell
  | leaf : ℕ → Cell
  | pair : ℕ → ℕ → Cell

structure Heap where
  next : ℕ
  mem : ℕ → Cell

def Heap.empty : Heap := ⟨0,fun _ => .nil⟩

def Heap.push (H : Heap) (c : Cell) : Heap :=
  ⟨H.next+1, fun p => if p=H.next then c else H.mem p⟩

def Ext (H J : Heap) (n : ℕ) :=
  H.next ≤ J.next ∧ J.next ≤ H.next+n ∧ ∀ p < H.next, J.mem p = H.mem p

theorem Ext.same (H : Heap) (n : ℕ) : Ext H H n :=
  ⟨le_rfl,Nat.le_add_right _ _,fun _ _ => rfl⟩

theorem Ext.push (H : Heap) (c : Cell) : Ext H (H.push c) 1 := by
  exact ⟨Nat.le_succ _,le_rfl,fun _ hp => by simp [Heap.push,hp.ne]⟩

theorem Ext.join {H J K : Heap} {a b n : ℕ} (u : Ext H J a) (v : Ext J K b) (h : a+b ≤ n) :
    Ext H K n := by
  refine ⟨u.1.trans v.1,?_,fun p hp => (v.2.2 p (hp.trans_le u.1)).trans (u.2.2 p hp)⟩
  have := u.2.1
  have := v.2.1
  omega

theorem Ext.relax {H J : Heap} {a b : ℕ} (u : Ext H J a) (h : a ≤ b) :
    Ext H J b := ⟨u.1,u.2.1.trans (Nat.add_le_add_left h _),u.2.2⟩

def Cell.legal (M p : ℕ) : Cell → Prop
  | .nat n => n ≤ M
  | .int z => z.natAbs ≤ M
  | .pair i j => i < p ∧ j < p
  | .leaf i => i < p
  | _ => True

def Sound (M : ℕ) (H : Heap) := ∀ p < H.next, (H.mem p).legal M p

theorem Sound.push {H : Heap} {M : ℕ} (s : Sound M H) {c : Cell} (h : c.legal M H.next) :
    Sound M (H.push c) := by
  intro p hp
  change p < H.next+1 at hp
  by_cases he : p=H.next
  · subst p; simpa [Heap.push] using h
  · simpa [Heap.push,he] using s p (by omega)

inductive At (H : Heap) : ℕ → Data → Prop where
  | nat (n) : p < H.next → H.mem p = .nat n → At H p (.nat n)
  | int (z) : p < H.next → H.mem p = .int z → At H p (.int z)
  | real (x) : p < H.next → H.mem p = .real x → At H p (.real x)
  | flag (b) : p < H.next → H.mem p = .flag b → At H p (.flag b)
  | nil : p < H.next → H.mem p = .nil → At H p .nil
  | leaf {i a} : p < H.next → H.mem p = .leaf i → At H i a → At H p (.leaf a)
  | pair {i j a b} : p < H.next → H.mem p = .pair i j → At H i a → At H j b → At H p (.pair a b)

variable {H J : Heap} {M p n : ℕ} {a b d : Data}

theorem At.lt (t : At H p a) : p < H.next := by cases t <;> assumption
theorem At.ext (t : At H p a) (e : Ext H J n) : At J p a := by
  induction t with
  | nat _ h r => exact .nat _ (h.trans_le e.1) ((e.2.2 _ h).trans r)
  | int _ h r => exact .int _ (h.trans_le e.1) ((e.2.2 _ h).trans r)
  | real _ h r => exact .real _ (h.trans_le e.1) ((e.2.2 _ h).trans r)
  | flag _ h r => exact .flag _ (h.trans_le e.1) ((e.2.2 _ h).trans r)
  | nil h r => exact .nil (h.trans_le e.1) ((e.2.2 _ h).trans r)
  | leaf h r _ ih => exact .leaf (h.trans_le e.1) ((e.2.2 _ h).trans r) ih
  | pair h r _ _ i j => exact .pair (h.trans_le e.1) ((e.2.2 _ h).trans r) i j

def Has (H : Heap) (d : Data) := ∃ p, At H p d

theorem Has.ext (ha : Has H a) (e : Ext H J n) : Has J a :=
  ha.elim (fun p t => ⟨p,t.ext e⟩)
theorem Has.left (h : Has H (.pair a b)) : Has H a := by
  obtain ⟨_,ht⟩ := h
  cases ht with | pair _ _ ha _ => exact ⟨_,ha⟩
theorem Has.right (h : Has H (.pair a b)) : Has H b := by
  obtain ⟨_,ht⟩ := h
  cases ht with | pair _ _ _ hb => exact ⟨_,hb⟩
theorem Has.child (h : Has H (.leaf a)) : Has H a := by
  obtain ⟨_,ht⟩ := h
  cases ht with | leaf _ _ ha => exact ⟨_,ha⟩

def Data.small (M : ℕ) : Data → Prop
  | .nat n => n ≤ M
  | .int z => z.natAbs ≤ M
  | .pair a b => a.small M ∧ b.small M
  | .leaf a => a.small M
  | _ => True

def Data.cells : Data → ℕ
  | .pair a b => a.cells+b.cells+1
  | .leaf a => a.cells+1
  | _ => 1

theorem Has.small (h : Has H d) (s : Sound M H) : d.small M := by
  obtain ⟨p,t⟩ := h
  induction t with
  | nat n h e => have he := s _ h; rw [e] at he; exact he
  | int n h e => have he := s _ h; rw [e] at he; exact he
  | real | flag | nil => trivial
  | leaf _ _ _ ih => exact ih
  | pair _ _ _ _ i j => exact ⟨i,j⟩

/-- A contiguous extension. Every added physical word and every fresh pointer is checked. -/
def More (M : ℕ) (H : Heap) (d : Data) (n : ℕ) :=
  ∃ J, Ext H J n ∧ Sound M J ∧ Has J d

theorem More.already (s : Sound M H) (h : Has H d) (n : ℕ) : More M H d n :=
  ⟨H,Ext.same _ _,s,h⟩

theorem More.relax (v : More M H d n) {k : ℕ} (h : n ≤ k) : More M H d k := by
  obtain ⟨J,e,s,u⟩ := v
  exact ⟨J,e.relax h,s,u⟩

theorem More.prev (v : More M J d n) {k l : ℕ} (e : Ext H J k) (h : k+n ≤ l) :
    More M H d l := by
  obtain ⟨K,he,s,u⟩ := v
  exact ⟨K,e.join he h,s,u⟩

theorem newPair (s : Sound M H) (ha : Has H a) (hb : Has H b) : More M H (.pair a b) 1 := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have e := Ext.push H (.pair i j)
  exact ⟨_, e,s.push (show i < H.next ∧ j < H.next from ⟨hi.lt,hj.lt⟩),
    H.next,.pair (Nat.lt_succ_self _) (by simp [Heap.push]) (hi.ext e) (hj.ext e)⟩

theorem newLeaf (s : Sound M H) (ha : Has H a) : More M H (.leaf a) 1 := by
  obtain ⟨i,hi⟩ := ha
  have e := Ext.push H (.leaf i)
  exact ⟨_,e,s.push hi.lt,H.next,.leaf (Nat.lt_succ_self _) (by simp [Heap.push]) (hi.ext e)⟩

theorem newNat (s : Sound M H) {k : ℕ} (hw : k ≤ M) : More M H (.nat k) 1 :=
  ⟨_,Ext.push H (.nat k),s.push hw,H.next,.nat k (Nat.lt_succ_self _) (by simp [Heap.push])⟩
theorem newInt (s : Sound M H) {z : ℤ} (hw : z.natAbs ≤ M) : More M H (.int z) 1 :=
  ⟨_,Ext.push H (.int z),s.push hw,H.next,.int z (Nat.lt_succ_self _) (by simp [Heap.push])⟩
theorem newReal (s : Sound M H) (x : ℝ) : More M H (.real x) 1 :=
  ⟨_,Ext.push H (.real x),s.push trivial,H.next,.real x (Nat.lt_succ_self _) (by simp [Heap.push])⟩
theorem newBool (s : Sound M H) (b : Bool) : More M H (.flag b) 1 :=
  ⟨_,Ext.push H (.flag b),s.push trivial,H.next,.flag b (Nat.lt_succ_self _) (by simp [Heap.push])⟩
theorem newNil (s : Sound M H) : More M H .nil 1 :=
  ⟨_,Ext.push H .nil,s.push trivial,H.next,.nil (Nat.lt_succ_self _) (by simp [Heap.push])⟩

theorem store_input (s : Sound M H) (hs : d.small M) : More M H d d.cells := by
  induction d generalizing H with
  | nat _ => exact newNat s hs
  | int _ => exact newInt s hs
  | real x => exact newReal s x
  | flag b => exact newBool s b
  | nil => exact newNil s
  | leaf a ih =>
    obtain ⟨_,e,h,w⟩ := ih s hs
    exact (newLeaf h w).prev e le_rfl
  | pair a b i j =>
    obtain ⟨_,ea,sa,ha⟩ := i s hs.1
    obtain ⟨_,eb,sb,hb⟩ := j sa hs.2
    exact (newPair sb (ha.ext eb) hb).prev (ea.join eb le_rfl) le_rfl

end RealT4.Machine
