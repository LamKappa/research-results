import Steiner.Language

/-!
# A flat read-only instruction bank

Instructions have no embedded programs. Each program occurrence has a
distinct address, assigned in preorder. The executable interpreter fetches
one instruction by its address. The recursion below is the compiler only.
-/

namespace KSum.BT.Machine

inductive Inst
  | copy
  | lit (x : D)
  | atom (op : Op)
  | seq (a b : ℕ)
  | both (a b : ℕ)
  | fork (c a b : ℕ)
  | fold (body : ℕ)
  | iter (body : ℕ)
  | descend (leaf join : ℕ)
deriving Repr, DecidableEq

abbrev Bank := List Inst

def nodes : Code → ℕ
  | .copy | .lit _ | .atom _ => 1
  | .seq a b | .both a b | .descend a b => 1 + nodes a + nodes b
  | .fork c a b => 1 + nodes c + nodes a + nodes b
  | .fold p | .iter p => 1 + nodes p

def literals : Code → ℕ
  | .copy | .atom _ => 0
  | .lit x => x.width
  | .seq a b | .both a b | .descend a b => literals a + literals b
  | .fork c a b => literals c + literals a + literals b
  | .fold p | .iter p => literals p

def size (p : Code) := nodes p + literals p

def emit : Code → ℕ → Bank
  | .copy, _ => [.copy]
  | .lit x, _ => [.lit x]
  | .atom op, _ => [.atom op]
  | .seq a b, i =>
    .seq (i+1) (i+1+nodes a) :: (emit a (i+1) ++ emit b (i+1+nodes a))
  | .both a b, i =>
    .both (i+1) (i+1+nodes a) :: (emit a (i+1) ++ emit b (i+1+nodes a))
  | .fork c a b, i =>
    .fork (i+1) (i+1+nodes c) (i+1+nodes c+nodes a) ::
      (emit c (i+1) ++ emit a (i+1+nodes c) ++ emit b (i+1+nodes c+nodes a))
  | .fold a, i => .fold (i+1) :: emit a (i+1)
  | .iter a, i => .iter (i+1) :: emit a (i+1)
  | .descend a b, i =>
    .descend (i+1) (i+1+nodes a) :: (emit a (i+1) ++ emit b (i+1+nodes a))

def compile (p : Code) : Bank := emit p 0

@[simp] theorem emit_length (p : Code) (i : ℕ) : (emit p i).length = nodes p := by
  induction p generalizing i <;> simp [emit, nodes, *] <;> omega

theorem nodes_pos (p : Code) : 0 < nodes p := by
  cases p <;> simp only [nodes] <;> omega

def Inst.literalSize : Inst → ℕ
  | .lit x => x.width
  | _ => 0

theorem emit_payload (p : Code) (i : ℕ) :
    ((emit p i).map Inst.literalSize).sum = literals p := by
  induction p generalizing i <;> simp [emit, Inst.literalSize, literals, *, add_assoc]

def Inst.refs : Inst → List ℕ
  | .copy | .lit _ | .atom _ => []
  | .seq a b | .both a b | .descend a b => [a,b]
  | .fork c a b => [c,a,b]
  | .fold p | .iter p => [p]

theorem refs_bound (p : Code) (i : ℕ) :
    ∀ w ∈ emit p i, ∀ j ∈ w.refs, j < i + nodes p := by
  induction p generalizing i with
  | copy | lit | atom => simp [emit, Inst.refs]
  | fold x ih | iter x ih =>
    rw [emit, List.forall_mem_cons, nodes]
    have hp := nodes_pos x
    refine ⟨?_, fun w hw j hj => (ih (i+1) w hw j hj).trans_le (by omega)⟩
    simp only [Inst.refs, List.mem_singleton]
    intro j he
    omega
  | seq a b ia ib | both a b ia ib | descend a b ia ib =>
    rw [emit, List.forall_mem_cons, List.forall_mem_append, nodes]
    have ha := nodes_pos a
    have hb := nodes_pos b
    refine ⟨?_, fun w hw j hj => (ia (i+1) w hw j hj).trans_le (by omega),
      fun w hw j hj => (ib (i+1+nodes a) w hw j hj).trans_le (by omega)⟩
    simp only [Inst.refs, List.mem_cons, List.not_mem_nil, or_false]
    intro j he
    omega
  | fork c a b ic ia ib =>
    rw [emit, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_append, nodes]
    have hc := nodes_pos c
    have ha := nodes_pos a
    have hb := nodes_pos b
    refine ⟨?_, ⟨fun w hw j hj => (ic (i+1) w hw j hj).trans_le (by omega),
       fun w hw j hj => (ia (i+1+nodes c) w hw j hj).trans_le (by omega)⟩,
      fun w hw j hj => (ib (i+1+nodes c+nodes a) w hw j hj).trans_le (by omega)⟩
    simp only [Inst.refs, List.mem_cons, List.not_mem_nil, or_false]
    intro j he
    omega

theorem compiled_refs (p : Code) (w : Inst) (hw : w ∈ compile p) (j : ℕ)
    (hj : j ∈ w.refs) : j < (compile p).length := by
  simpa [compile] using refs_bound p 0 w hw j hj

/-- An address field has a unary encoding padded to N+1 bits, where N
is the bank length. Each record has a 16-bit opcode field, three such
address fields, and the actual tape of a literal if there is one. -/
def romBits (m : Bank) :=
  m.length * (16 + 3 * (m.length + 1)) + (m.map Inst.literalSize).sum

theorem compiled_size (p : Code) : romBits (compile p) ≤ 24 * (size p + 1)^2 := by
  rw [romBits, compile, emit_length, emit_payload, size]
  nlinarith

/-- A proof-level correspondence between syntax and the code at an address. -/
inductive At (m : Bank) : ℕ → Code → Prop
  | copy {i} (read : m[i]? = some .copy) : At m i .copy
  | lit {i x} (read : m[i]? = some (.lit x)) : At m i (.lit x)
  | atom {i op} (read : m[i]? = some (.atom op)) : At m i (.atom op)
  | seq {i a b p q} (read : m[i]? = some (.seq a b)) (l : At m a p) (r : At m b q) :
      At m i (.seq p q)
  | both {i a b p q} (read : m[i]? = some (.both a b)) (l : At m a p) (r : At m b q) :
      At m i (.both p q)
  | fork {i c a b r p q} (read : m[i]? = some (.fork c a b)) (t : At m c r)
      (l : At m a p) (right : At m b q) : At m i (.fork r p q)
  | fold {i a p} (read : m[i]? = some (.fold a)) (body : At m a p) : At m i (.fold p)
  | iter {i a p} (read : m[i]? = some (.iter a)) (body : At m a p) : At m i (.iter p)
  | descend {i a b p q} (read : m[i]? = some (.descend a b))
      (leaf : At m a p) (join : At m b q) : At m i (.descend p q)

theorem At.valid {m : Bank} {i : ℕ} {p : Code} (h : At m i p) : i < m.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp ‹_›).choose

private theorem entry (s t : Bank) (a : Inst) : (s ++ a :: t)[s.length]? = some a := by
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private theorem layout (p : Code) (s t : Bank) :
    At (s ++ emit p s.length ++ t) s.length p := by
  induction p generalizing s t with
  | copy => exact At.copy (by simp [emit])
  | lit x => exact At.lit (by simp [emit])
  | atom op => exact At.atom (by simp [emit])
  | seq a b ia ib =>
    let w := Inst.seq (s.length+1) (s.length+1+nodes a)
    apply At.seq (a := s.length+1) (b := s.length+1+nodes a)
    · simp only [emit, List.append_assoc, List.cons_append]; exact entry ..
    · simpa [w, emit] using ia (s ++ [w]) (emit b (s.length+1+nodes a) ++ t)
    · simpa [w, emit, add_assoc, add_comm, add_left_comm] using ib (s ++ [w] ++ emit a (s.length+1)) t
  | both a b ia ib =>
    let w := Inst.both (s.length+1) (s.length+1+nodes a)
    apply At.both (a := s.length+1) (b := s.length+1+nodes a)
    · simp only [emit, List.append_assoc, List.cons_append]; exact entry ..
    · simpa [w, emit] using ia (s ++ [w]) (emit b (s.length+1+nodes a) ++ t)
    · simpa [w, emit, add_assoc, add_comm, add_left_comm] using ib (s ++ [w] ++ emit a (s.length+1)) t
  | fork c a b ic ia ib =>
    let w := Inst.fork (s.length+1) (s.length+1+nodes c) (s.length+1+nodes c+nodes a)
    apply At.fork (c := s.length+1) (a := s.length+1+nodes c) (b := s.length+1+nodes c+nodes a)
    · simp only [emit, List.append_assoc, List.cons_append]; exact entry ..
    · simpa [w, emit] using ic (s ++ [w])
        (emit a (s.length+1+nodes c) ++ emit b (s.length+1+nodes c+nodes a) ++ t)
    · simpa [w, emit, add_assoc, add_comm, add_left_comm] using ia (s ++ [w] ++ emit c (s.length+1))
        (emit b (s.length+1+nodes c+nodes a) ++ t)
    · simpa [w, emit, add_assoc, add_comm, add_left_comm] using ib
        (s ++ [w] ++ emit c (s.length+1) ++ emit a (s.length+1+nodes c)) t
  | fold a ia =>
    apply At.fold (a := s.length+1)
    · simp only [emit, List.append_assoc, List.cons_append]; exact entry ..
    · let w := Inst.fold (s.length+1)
      simpa [w, emit] using ia (s ++ [w]) t
  | iter a ia =>
    apply At.iter (a := s.length+1)
    · simp only [emit, List.append_assoc, List.cons_append]; exact entry ..
    · let w := Inst.iter (s.length+1)
      simpa [w, emit] using ia (s ++ [w]) t
  | descend a b ia ib =>
    let w := Inst.descend (s.length+1) (s.length+1+nodes a)
    apply At.descend (a := s.length+1) (b := s.length+1+nodes a)
    · simp only [emit, List.append_assoc, List.cons_append]; exact entry ..
    · simpa [w, emit] using ia (s ++ [w]) (emit b (s.length+1+nodes a) ++ t)
    · simpa [w, emit, add_assoc, add_comm, add_left_comm] using ib (s ++ [w] ++ emit a (s.length+1)) t

theorem compiled (p : Code) : At (compile p) 0 p := by
  simpa [compile] using layout p [] []

end KSum.BT.Machine

/-!
# One-register machine with an explicit stack

One transition reads a register, pops one fixed-control frame, fetches
an instruction and replaces the register and the top zero to two frames.
The rest of the stack is untouched. The step has no access to Code.run.
The cost is an annotation and is not a register of the machine.
-/

namespace KSum.BT.Machine

inductive Tag
  | call | second | pack | branch | spine | times | feed | post | right | join
deriving Repr, DecidableEq

def tags : List Tag := [.call,.second,.pack,.branch,.spine,.times,.feed,.post,.right,.join]

theorem mem_tags (t : Tag) : t ∈ tags := by cases t <;> decide

structure Frame where
  tag : Tag
  pc : ℕ
  saved : D
deriving Repr, DecidableEq

structure State where
  acc : D
  stack : List Frame
deriving Repr, DecidableEq

structure Action where
  value : D
  push : List Frame
  scans : ℕ
deriving Repr, DecidableEq

def call (i : ℕ) : Frame := ⟨.call, i, .nil⟩

def start (x : D) : State := ⟨x, [call 0]⟩
def stop (y : D) : State := ⟨y, []⟩

/-- Enter an instruction at address i. A later call is already an
explicit frame, so sequencing does not need an interpreter return stack. -/
def enter (i : ℕ) (x : D) : Inst → Action
  | .copy => ⟨x, [], 0⟩
  | .lit y => ⟨y, [], 0⟩
  | .atom op => let z := op.run x; ⟨z.1, [], z.2⟩
  | .seq a b => ⟨x, [call a, call b], 0⟩
  | .both a b => ⟨x, [call a, ⟨.second,b,x⟩], 0⟩
  | .fork c _ _ => ⟨x, [call c, ⟨.branch,i,x⟩], 0⟩
  | .fold b => ⟨x.tail.tail, [⟨.spine,b,.pair x.head x.tail.head⟩], 0⟩
  | .iter b => ⟨.nat x.tail.tail.num, [⟨.times,b,.pair x.head x.tail.head⟩], 0⟩
  | .descend _ _ => ⟨x.tail, [⟨.post,i,x.head⟩], 0⟩

def spineStep (i : ℕ) (ctx : D) : D → Action
  | .pair u v => ⟨v, [⟨.spine,i,ctx⟩, ⟨.feed,i,.pair ctx.head u⟩], 0⟩
  | _ => ⟨ctx.tail, [], 0⟩

/-- The counter is a binary word in the register. The zero test and
predecessor use a scan, and all saved counter copies are charged. -/
def timesStep (i : ℕ) (ctx : D) : ℕ → Action
  | 0 => ⟨ctx.tail, [], WordOps.Binary.scan (Bits.bitLength 0)⟩
  | j+1 => ⟨.nat j, [⟨.times,i,ctx⟩, ⟨.feed,i,.pair ctx.head (.nat j)⟩],
      WordOps.Binary.scan (Bits.bitLength (j+1))⟩

def postStep (i a : ℕ) (env : D) : D → Action
  | .pair v (.pair l r) => ⟨l, [⟨.post,i,env⟩, ⟨.right,i,.pair env (.pair v r)⟩], 0⟩
  | x => ⟨.pair env x.head, [call a], 0⟩

/-- Branch and postorder frames refer back to the instruction that
created them. All other saved control addresses name their next child. -/
def resume (f : Frame) (w : Inst) (x : D) : Action :=
  let a := f.saved
  let i := f.pc
  match f.tag with
  | .call => enter i x w
  | .second => ⟨a, [call i, ⟨.pack,i,x⟩], 0⟩
  | .pack => ⟨.pair a x, [], 0⟩
  | .branch =>
    match w with
    | .fork _ u v => ⟨a, [call (if x.test then u else v)], 0⟩
    | _ => ⟨.nil, [], 0⟩
  | .spine => spineStep i a x
  | .times => timesStep i a x.num
  | .feed => ⟨.pair a.head (.pair a.tail x), [call i], 0⟩
  | .post =>
    match w with
    | .descend u _ => postStep i u a x
    | _ => ⟨.nil, [], 0⟩
  | .right =>
    match w with
    | .descend _ v =>
      ⟨a.tail.tail, [⟨.post,i,a.head⟩, ⟨.join,v,.pair a.head (.pair a.tail.head x)⟩], 0⟩
    | _ => ⟨.nil, [], 0⟩
  | .join =>
    ⟨.pair a.head (.pair a.tail.head (.pair a.tail.tail x)), [call i], 0⟩

def fire (m : Bank) (f : Frame) (x : D) : Action :=
  resume f (m[f.pc]?.getD .copy) x

theorem bounded_push (f : Frame) (w : Inst) (x : D) :
    (resume f w x).push.length ≤ 2 := by
  cases f with
  | mk tag i saved =>
    cases tag <;> simp only [resume]
    · cases w <;> simp [enter]
    · exact le_rfl
    · exact Nat.zero_le _
    · cases w <;> simp
    · unfold spineStep
      split <;> simp
    · unfold timesStep
      split <;> simp
    · exact Nat.le_succ _
    · cases w <;> simp
      unfold postStep
      split <;> simp
    · cases w <;> simp
    · exact Nat.le_succ _

/-- Data traffic, in tape bits plus one unit per created frame.
Program addresses and physical access to the bank are counted separately. -/
def load (k : List Frame) := (k.map fun f => 1 + f.saved.width).sum

def volume (s : State) := s.acc.width + load s.stack

def traffic (f : Frame) (x : D) (y : Action) :=
  1 + f.saved.width + x.width + y.value.width + load y.push + y.scans

def commit (y : Action) (k : List Frame) : State := ⟨y.value, y.push ++ k⟩

def step (m : Bank) : State → Option (State × ℕ)
  | ⟨_,[]⟩ => none
  | ⟨x,f :: k⟩ =>
    let y := fire m f x
    some (commit y k, traffic f x y)

/-- A sequence of actual deterministic local transitions with exact
traffic. Well-formed addresses are proved during simulation. -/
inductive Path (m : Bank) : State → State → ℕ → Prop
  | empty (s : State) : Path m s s 0
  | tick (f : Frame) (x : D) (k : List Frame) (y : Action)
      (live : f.pc < m.length) (ok : fire m f x = y) :
      Path m ⟨x,f :: k⟩ (commit y k) (traffic f x y)
  | trans {s t u : State} {a b : ℕ} (l : Path m s t a) (r : Path m t u b) :
      Path m s u (a+b)

theorem growth (f : Frame) (x : D) (k : List Frame) (y : Action) :
    volume (commit y k) ≤ volume ⟨x,f::k⟩ + traffic f x y := by
  simp only [volume, commit, traffic, load, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons]
  omega

variable {m : Bank} {s t : State} {n : ℕ}

theorem Path.volume_le (h : Path m s t n) : volume t ≤ volume s + n := by
  induction h with
  | empty => exact le_rfl
  | tick => exact growth ..
  | trans _ _ a b => omega

def Live (m : Bank) (s : State) : Prop := ∀ f ∈ s.stack, f.pc < m.length

theorem Path.live (h : Path m s t n) (ht : Live m t) : Live m s := by
  induction h with
  | empty => exact ht
  | tick f x k y live =>
    exact List.forall_mem_cons.mpr ⟨live, fun w hw => ht w (List.mem_append_right _ hw)⟩
  | trans _ _ a b => exact a (b ht)

/-- The finite control alphabet depends only on the static bank length. -/
def controls (m : Bank) : List (Tag × ℕ) :=
  tags.flatMap fun t => (List.range m.length).map fun i => (t,i)

theorem Live.control (h : Live m s) {f : Frame} (hf : f ∈ s.stack) :
    (f.tag, f.pc) ∈ controls m :=
  List.mem_flatMap.mpr ⟨f.tag, mem_tags _, List.mem_map_of_mem (List.mem_range.mpr (h f hf))⟩

theorem controls_length (m : Bank) : (controls m).length = 10 * m.length := by
  simp only [controls, List.length_flatMap, List.length_map, List.length_range, List.map_const',
    List.sum_replicate, smul_eq_mul]
  rfl

theorem stack_length_le (s : State) : s.stack.length ≤ volume s := by
  have h : ∀ k, List.length k ≤ load k := by
    intro k
    induction k with
    | nil => simp [load]
    | cons f k ih =>
      have hs : load (f::k) = 1 + f.saved.width + load k := rfl
      rw [List.length_cons, hs]
      omega
  exact (h s.stack).trans (Nat.le_add_left ..)

end KSum.BT.Machine

/-!
# Simulation of the three recursive control patterns

The invariant is quantified over any untouched continuation. A term for
the returned register pays for a parent's subsequent reads and copies.
Costs are sums over transitions, not allowances assigned to inputs.
-/

namespace KSum.BT.Machine

def Performs (m : Bank) (f : Frame) (x : D) (r : Code.Result) : Prop :=
  ∀ k : List Frame, ∃ t, Path m ⟨x,f::k⟩ ⟨r.1,k⟩ t ∧ t + 8*r.1.width ≤ 64*r.2

theorem head_bound (x : D) : x.head.width ≤ x.width := by
  cases x <;> simp [D.head] <;> omega

theorem tail_bound (x : D) : x.tail.width ≤ x.width := by
  cases x <;> simp [D.tail] <;> omega

theorem num_bound (x : D) : (D.nat x.num).width ≤ x.width + 5 := by
  cases x <;> simp [D.num] <;> norm_num [Bits.bitLength]

variable {m : Bank} {i a b : ℕ} {p q : Code}

theorem performs_spine (hi : i < m.length)
    (body : ∀ x, Performs m (call i) x (p.run x)) (env init v : D) :
    Performs m ⟨.spine,i,.pair env init⟩ v (Code.spine p.run env init v) := by
  induction v using Code.spine.induct p.run env init with
  | case1 x xs ih =>
    rw [Code.spine.eq_1]
    intro k
    let t := Code.spine p.run env init xs
    let f : Frame := ⟨.feed,i,.pair env x⟩
    let s : Frame := ⟨.spine,i,.pair env init⟩
    let z := D.pair env (.pair x t.1)
    have go := Path.tick (m := m) s (.pair x xs) k ⟨xs,[s,f],0⟩ hi rfl
    obtain ⟨_, walk, hw⟩ := ih (f::k)
    have applyBody := Path.tick (m := m) f t.1 k ⟨z,[call i],0⟩ hi rfl
    obtain ⟨_, val, hv⟩ := body z k
    refine ⟨_, go.trans (walk.trans (applyBody.trans val)), ?_⟩
    simp [traffic, load, s, f, call, z, t, Code.pass] at hv ⊢
    omega
  | case2 x h =>
    rw [Code.spine.eq_2 _ _ _ _ h]
    intro k
    have go := Path.tick (m := m) ⟨.spine,i,.pair env init⟩ x k ⟨init,[],0⟩ hi (by
      change spineStep i (.pair env init) x = _
      rw [spineStep.eq_2 _ _ _ h]; rfl)
    exact ⟨_, go, by simp [traffic, load, Code.pass]; omega⟩

theorem performs_times (hi : i < m.length)
    (body : ∀ x, Performs m (call i) x (p.run x)) (env init : D) (n : ℕ) :
    Performs m ⟨.times,i,.pair env init⟩ (.nat n) (Code.times p.run env init n) := by
  induction n with
  | zero =>
    rw [Code.times]
    intro k
    have go := Path.tick (m := m) ⟨.times,i,.pair env init⟩ (.nat 0) k
      ⟨init,[],WordOps.Binary.scan (Bits.bitLength 0)⟩ hi rfl
    exact ⟨_, go, by
      simp [traffic, load, Code.pass, WordOps.Binary.scan, WordOps.Binary.width]
      omega⟩
  | succ n ih =>
    rw [Code.times]
    intro k
    let t := Code.times p.run env init n
    let f : Frame := ⟨.feed,i,.pair env (.nat n)⟩
    let s : Frame := ⟨.times,i,.pair env init⟩
    let z := D.pair env (.pair (.nat n) t.1)
    have go := Path.tick (m := m) s (.nat (n+1)) k
      ⟨.nat n,[s,f],WordOps.Binary.scan (Bits.bitLength (n+1))⟩ hi rfl
    obtain ⟨_, walk, hw⟩ := ih (f::k)
    have applyBody := Path.tick (m := m) f t.1 k ⟨z,[call i],0⟩ hi rfl
    obtain ⟨_, val, hv⟩ := body z k
    refine ⟨_, go.trans (walk.trans (applyBody.trans val)), ?_⟩
    have monotone : Bits.bitLength n ≤ Bits.bitLength (n+1) := WordOps.bitLength_mono (Nat.le_succ n)
    simp [traffic, load, s, f, call, z, t, Code.pass,
      WordOps.Binary.scan, WordOps.Binary.width] at hv ⊢
    omega

theorem performs_post (read : m[i]? = some (.descend a b)) (hb : b < m.length)
    (leaf : ∀ x, Performs m (call a) x (p.run x)) (join : ∀ x, Performs m (call b) x (q.run x))
    (env v : D) :
    Performs m ⟨.post,i,env⟩ v (Code.post p.run q.run env v) := by
  have hi := (List.getElem?_eq_some_iff.mp read).choose
  induction v using Code.post.induct p.run q.run env with
  | case1 x l r il ir =>
    rw [Code.post.eq_1]
    intro k
    let left := Code.post p.run q.run env l
    let right := Code.post p.run q.run env r
    let main : Frame := ⟨.post,i,env⟩
    let afterL : Frame := ⟨.right,i,.pair env (.pair x r)⟩
    let afterR : Frame := ⟨.join,b,.pair env (.pair x left.1)⟩
    let z := D.pair env (.pair x (.pair left.1 right.1))
    have go := Path.tick (m := m) main (.pair x (.pair l r)) k
      ⟨l,[main,afterL],0⟩ hi (by simp [fire, main, read, resume, postStep, afterL])
    obtain ⟨_, wl, hl⟩ := il (afterL::k)
    have switchSide := Path.tick (m := m) afterL left.1 k ⟨r,[main,afterR],0⟩ hi
      (by simp [fire, afterL, read, resume, D.head, D.tail, main, afterR])
    obtain ⟨_, wr, hr⟩ := ir (afterR::k)
    have combine := Path.tick (m := m) afterR right.1 k ⟨z,[call b],0⟩ hb rfl
    obtain ⟨_, val, hv⟩ := join z k
    refine ⟨_, go.trans (wl.trans (switchSide.trans (wr.trans (combine.trans val)))), ?_⟩
    simp [traffic, load, main, afterL, afterR, call, z, left, right, Code.pass] at hv ⊢
    omega
  | case2 x h =>
    rw [Code.post.eq_2 _ _ _ _ h]
    intro k
    let z := D.pair env x.head
    have go := Path.tick (m := m) ⟨.post,i,env⟩ x k ⟨z,[call a],0⟩ hi (by
      simp only [fire, read, Option.getD_some, resume]
      rw [postStep.eq_2 _ _ _ _ h])
    obtain ⟨_, val, hv⟩ := leaf z k
    refine ⟨_, go.trans val, ?_⟩
    have hw := head_bound x
    simp [traffic, load, call, z, Code.pass] at hv ⊢
    omega

end KSum.BT.Machine

/-!
# Simulation of every closed source program

The proof follows addresses in the compiled bank. All dynamic transitions
are those of the same small-step machine. There is no global fuel or
knowledge of the source execution cost in the transition function.
-/

namespace KSum.BT.Machine

variable {m : Bank} {i : ℕ} {p : Code}

private theorem beginCall {w : Inst} (read : m[i]? = some w) (x : D) (k : List Frame) :
    Path m ⟨x,call i::k⟩ (commit (enter i x w) k) (traffic (call i) x (enter i x w)) :=
  Path.tick _ _ _ _ (List.getElem?_eq_some_iff.mp read).choose
    (by simp [fire, resume, call, read])

theorem performs_run (h : At m i p) : ∀ x, Performs m (call i) x (p.run x) := by
  induction h with
  | copy read =>
    intro x k
    exact ⟨_, beginCall read x k, by simp [traffic, call, enter, load, Code.run, Code.pass]; omega⟩
  | lit read =>
    intro x k
    exact ⟨_, beginCall read x k, by simp [traffic, call, enter, load, Code.run, Code.pass]; omega⟩
  | atom read =>
    intro x k
    exact ⟨_, beginCall read x k, by simp [traffic, call, enter, load, Code.run, Code.pass]; omega⟩
  | @seq i a b p q read _ _ lp rq =>
    intro x k
    obtain ⟨_, left, hl⟩ := lp x (call b :: k)
    obtain ⟨_, right, hr⟩ := rq (p.run x).1 k
    refine ⟨_, (beginCall read x k).trans (left.trans right), ?_⟩
    simp [traffic, call, enter, load, Code.run, Code.pass]
    omega
  | @both i a b p q read _ alive lp rq =>
    intro x k
    let first := (p.run x).1
    let second := (q.run x).1
    let f : Frame := ⟨.second,b,x⟩
    let g : Frame := ⟨.pack,b,first⟩
    obtain ⟨_, left, hl⟩ := lp x (f :: k)
    have reload := Path.tick (m := m) f first k ⟨x,[call b,g],0⟩ alive.valid rfl
    obtain ⟨_, right, hr⟩ := rq x (g::k)
    have pack := Path.tick (m := m) g second k ⟨.pair first second,[],0⟩ alive.valid rfl
    refine ⟨_, (beginCall read x k).trans (left.trans (reload.trans (right.trans pack))), ?_⟩
    simp [traffic, call, enter, load, f, g, first, second, Code.run, Code.pass]
    omega
  | @fork i c a b t p q read _ _ _ check lp rq =>
    intro x k
    let v := (t.run x).1
    let f : Frame := ⟨.branch,i,x⟩
    obtain ⟨_, test, ht⟩ := check x (f :: k)
    have select := Path.tick (m := m) f v k ⟨x,[call (if v.test then a else b)],0⟩
      (List.getElem?_eq_some_iff.mp read).choose (by simp [fire, resume, f, read])
    have selected : Performs m (call (if v.test then a else b)) x
        (if v.test then p.run x else q.run x) := by
      split
      · exact lp x
      · exact rq x
    obtain ⟨_, branch, hb⟩ := selected k
    refine ⟨_, (beginCall read x k).trans (test.trans (select.trans branch)), ?_⟩
    simp [traffic, call, enter, load, f, v, Code.run, Code.pass] at hb ⊢
    omega
  | @fold i a p read hp runBody =>
    intro x k
    obtain ⟨_, tail, ht⟩ :=
      performs_spine hp.valid runBody x.head x.tail.head x.tail.tail k
    refine ⟨_, (beginCall read x k).trans tail, ?_⟩
    have hh := head_bound x
    have hth := (head_bound x.tail).trans (tail_bound x)
    have htt := (tail_bound x.tail).trans (tail_bound x)
    simp [traffic, call, enter, load, Code.run, Code.pass]
    omega
  | @iter i a p read hp runBody =>
    intro x k
    obtain ⟨_, tail, ht⟩ :=
      performs_times hp.valid runBody x.head x.tail.head x.tail.tail.num k
    refine ⟨_, (beginCall read x k).trans tail, ?_⟩
    have hh := head_bound x
    have hth := (head_bound x.tail).trans (tail_bound x)
    have htt := (tail_bound x.tail).trans (tail_bound x)
    have hw := num_bound x.tail.tail
    simp [traffic, call, enter, load, Code.run, Code.pass] at hw ⊢
    omega
  | @descend i a b p q read _ hq leaf join =>
    intro x k
    obtain ⟨_, post, ht⟩ := performs_post read hq.valid leaf join x.head x.tail k
    refine ⟨_, (beginCall read x k).trans post, ?_⟩
    have hh := head_bound x
    have ht' := tail_bound x
    simp [traffic, call, enter, load, Code.run, Code.pass]
    omega

theorem simulate (p : Code) (x : D) :
    ∃ t, Path (compile p) (start x) (stop (p.run x).1) t ∧ t ≤ 64*(p.run x).2 := by
  obtain ⟨t, h, hb⟩ := performs_run (compiled p) x []
  exact ⟨t, h, by omega⟩

end KSum.BT.Machine
