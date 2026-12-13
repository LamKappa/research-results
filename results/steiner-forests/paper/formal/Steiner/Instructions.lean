import Steiner.BitArithmetic
import Steiner.Control

/-!
# Finite executions in the one-bit calculus

A trajectory and its length are proof objects. The loop has no access
to either. The state program must compute the continuation bit on every
round, and must compute its actual successor whenever that bit is set.
-/

namespace KSum.BT.One.Control

structure Device (A : Type) where
  encode : A → W
  more : A → Bool
  step : A → A
  valid : A → Prop

variable {A : Type} {d : Device A} {s t v : A} {a b c m n q : ℕ}

def Trip (d : Device A) (s t : A) (duration capacity : ℕ) : Prop :=
  ∃ j ≤ duration, ∃ w : ℕ → A, w 0 = s ∧ w j = t ∧
    (∀ k < j, d.more (w k) = true ∧ d.valid (w k) ∧ d.step (w k) = w (k+1)) ∧
    ∀ k ≤ j, (d.encode (w k)).length ≤ capacity

theorem Trip.nil (hs : (d.encode s).length ≤ m) : Trip d s s 0 m :=
  ⟨0, le_rfl, fun _ => s, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => hs⟩

theorem Trip.one (run : d.more s = true) (valid : d.valid s) (step : d.step s = t)
    (hs : (d.encode s).length ≤ m) (ht : (d.encode t).length ≤ m) : Trip d s t 1 m := by
  refine ⟨1,le_rfl,fun i => if i=0 then s else t,rfl,rfl,?_,?_⟩
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨run,valid,step⟩
  · intro i _
    dsimp only
    split <;> assumption

theorem Trip.mono (h : Trip d s t a m) (ha : a ≤ b) (hm : m ≤ n) : Trip d s t b n := by
  obtain ⟨j,hj,w,first,last,run,cap⟩ := h
  exact ⟨j,hj.trans ha,w,first,last,run,fun k hk => (cap k hk).trans hm⟩

theorem Trip.out (h : Trip d s t a m) : (d.encode t).length ≤ m := by
  obtain ⟨j,_,w,_,last,_,cap⟩ := h
  exact last ▸ cap j le_rfl

theorem Trip.chain (h : Trip d s t a m) (g : Trip d t v b n) (time : a+b ≤ c)
    (first : m ≤ q) (second : n ≤ q) : Trip d s v c q := by
  obtain ⟨j,hj,w,hw,ew,run,cap⟩ := h
  obtain ⟨l,hl,z,hz,ez,follow,bound⟩ := g
  let u (i : ℕ) := if i ≤ j then w i else z (i-j)
  have left (i) (hi : i ≤ j) : u i = w i := ite_eq_left hi
  have right (i) (hi : j ≤ i) : u i = z (i-j) := by
    by_cases eq : i = j
    · subst i
      rw [left _ le_rfl,Nat.sub_self,ew,hz]
    · exact ite_eq_right (by omega)
  refine ⟨j+l, by omega,u, (left 0 (Nat.zero_le j)).trans hw, ?_, ?_, ?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,ez]
  · intro i hi
    by_cases lt : i < j
    · rw [left _ lt.le,left _ lt]
      exact run i lt
    · rw [right _ (by omega),right _ (by omega),
        show i+1-j = i-j+1 by omega]
      exact follow _ (by omega)
  · intro i hi
    by_cases le : i ≤ j
    · rw [left _ le]
      exact (cap i le).trans first
    · rw [right _ (by omega)]
      exact (bound _ (by omega)).trans second

def Computable (d : Device A) : Prop :=
  (∀ {Δ : World} (x : Δ.I → A), Works Δ (fun i => d.encode (x i)) →
      Works Δ (fun i => [d.more (x i)])) ∧
  ∀ {Δ : World} (x : Δ.I → A), Works Δ (fun i => d.encode (x i)) →
    (∀ i, d.more (x i) = true) → (∀ i, d.valid (x i)) →
    Works Δ (fun i => d.encode (d.step (x i)))

theorem Computable.run {Γ : World} {s t : Γ.I → A} {dur cap : Γ.I → ℕ}
    (hd : Computable d) (sd : Fits Γ dur) (sc : Fits Γ cap)
    (paths : ∀ i, Trip d (s i) (t i) (dur i) (cap i))
    (halt : ∀ i, d.more (t i) = false) (init : Works Γ (fun i => d.encode (s i))) :
    Works Γ (fun i => d.encode (t i)) := by
  choose n hn w first last run lengths using paths
  let words := fun i j => d.encode (w i j)
  have time : Fits Γ n := sd.mono hn
  have bound : Poly (fun r : Rounds Γ n => Γ.n r.1)
      (fun r => (words r.1 r.2).length) :=
    (sc.lift (fun r : Rounds Γ n => r.1) Poly.base).mono fun r =>
      lengths _ _ (Nat.le_of_lt_succ r.2.isLt)
  have start : Works Γ (fun i => words i 0) := init.congr fun i => congrArg d.encode (first i).symm
  let Δ := rounds Γ n words bound
  let x := fun r : Δ.I => w r.1 r.2
  let active := fun r : Δ.I => r.2.val < n r.1
  have state : Works Δ (fun i => d.encode (x i)) := Works.input Δ
  have detect : Works Δ (fun i => [decide (active i)]) := by
    refine (hd.1 x state).congr ?_
    intro r
    have lim := r.2.isLt
    by_cases h : active r
    · simp only [decide_eq_true h, x, (run _ _ h).1]
    · have eq : r.2.val = n r.1 := by unfold active at h; omega
      simp only [decide_eq_false h, x, eq, last, halt]
  refine (Works.loop n words time bound start ?_).congr (fun i => congrArg d.encode (last i))
  refine Works.piecewise active detect ?_ ?_
  · intro Θ u live
    have next := hd.2 (fun i => x (u i)) (state.via u)
      (fun i => (run _ _ (live i)).1) (fun i => (run _ _ (live i)).2.1)
    refine (next.push true).congr ?_
    intro i
    have h := live i
    unfold active at h
    simp only [answer, ite_eq_left h, words, x, (run _ _ h).2.2]
  · intro Θ u done
    refine ((state.via u).push false).congr ?_
    intro i
    have h := done i
    unfold active at h
    simp only [answer, ite_eq_right h]
    rfl

end KSum.BT.One.Control

/-!
# A single prefix scan for D.tape

The debt stack has three symbols. A pair creates two pending nodes.
A field remains pending while its unary header pushes one raw-bit
obligation per digit. A rational creates a sign bit and two fields.
Only a bounded number of symbols is inspected at a step.
-/

namespace KSum.BT.One.Control.Reader

inductive Need | node | field | skip

def token : Need → W
  | .node => [false,false]
  | .field => [false,true]
  | .skip => [true,false]

def debt (tasks : List Need) := tasks.flatMap token

theorem debt_cons (a : Need) (l : List Need) : debt (a::l) = token a ++ debt l := rfl

theorem debt_size (l : List Need) : (debt l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [debt_cons,List.length_append,ih,List.length_cons]
    cases a <;> simp [token] <;> omega

structure Cursor where
  todo : List Need
  done : W
  rest : W

def encode (x : Cursor) := pack (debt x.todo) (pack x.done x.rest)

theorem space (x : Cursor) :
    (encode x).length = 4*x.todo.length+2+2*x.done.length+x.rest.length := by
  rw [encode, length_pack, length_pack, debt_size]
  omega

def node (a b : Bool) (l : List Need) : List Need :=
  if a then if b then .skip :: .field :: .field :: l else .field :: l
  else if b then .node :: .node :: l else l

def step (s : Cursor) : Cursor :=
  let a := s.rest.headD false
  let b := s.rest.tail.headD false
  match s.todo with
  | [] => s
  | .node :: l => ⟨node a b l, b::a::s.done, s.rest.tail.tail⟩
  | .field :: l => ⟨if a then .field :: .skip :: l else l, a::s.done, s.rest.tail⟩
  | .skip :: l => ⟨l, a::s.done, s.rest.tail⟩

def reader : Device Cursor :=
  ⟨encode, fun s => !s.todo.isEmpty, step, fun _ => True⟩

theorem growth (s : Cursor) : (encode (step s)).length ≤ (encode s).length + 16 := by
  rw [space,space]
  rcases s with ⟨l,p,t⟩
  cases l with
  | nil => exact Nat.le_add_right _ _
  | cons a l =>
    cases a <;> simp only [step, node] <;> (try split_ifs) <;>
      simp only [List.length_cons,List.length_tail] <;> omega

theorem computable : Computable reader := by
  constructor
  · intro Δ x h
    change Works Δ (fun i => pack (debt (x i).todo) (pack (x i).done (x i).rest)) at h
    refine h.fst.empty.bnot.congr ?_
    intro i
    change [!(debt (x i).todo).isEmpty] = [!(x i).todo.isEmpty]
    cases (x i).todo with
    | nil => rfl
    | cons a => cases a <;> rfl
  · intro Δ x h run _
    change Works Δ (fun i => pack (debt (x i).todo) (pack (x i).done (x i).rest)) at h
    have skip := h.fst.head
    have field := h.fst.pop.head
    have k := h.fst.pop.pop
    have prev := h.snd.fst
    have rest := h.snd.snd
    have a := rest.head
    have b := rest.pop.head
    have done := a.cons prev
    have n := a.cond
      (b.cond ((Works.const (debt [.skip,.field,.field])).append k)
        ((Works.const (token .field)).append k))
      (b.cond ((Works.const (debt [.node,.node])).append k) k)
    have fld := a.cond ((Works.const (debt [.field,.skip])).append k) k
    have one := done.pair rest.pop
    have two := (b.cons done).pair rest.pop.pop
    refine (skip.cond (k.pair one) (field.cond (fld.pair one) (n.pair two))).congr ?_
    intro i
    have hi := run i
    generalize x i = s at hi ⊢
    rcases s with ⟨l,p,t⟩
    cases l with
    | nil => contradiction
    | cons u l =>
      cases u <;> simp only [reader,encode,step] <;> cases t.headD false <;>
        cases t.tail.headD false <;> rfl

/-- A consumed prefix is accumulated backwards. Both the remaining
obligations and the unconsumed suffix are arbitrary. -/
def Reads (before : List Need) (bits : W) (after : List Need) : Prop :=
  ∀ p t, let s : Cursor := ⟨before,p,bits++t⟩
         Trip reader s ⟨after,bits.reverse ++ p,t⟩ bits.length ((encode s).length + 16*bits.length)

variable {l m r : List Need} {a b : W}

theorem Reads.chain (h : Reads l a m) (g : Reads m b r) : Reads l (a++b) r := by
  intro p t
  have first := h p (b++t)
  have last := g (a.reverse++p) t
  have hm := first.out
  dsimp only [reader] at hm
  dsimp only
  rw [List.append_assoc,List.reverse_append,List.append_assoc,List.length_append]
  refine first.chain last le_rfl ?_ ?_ <;> omega

private theorem single (l : List Need) (bits : W) (r : List Need)
    (go : l ≠ []) (hn : 1 ≤ bits.length)
    (hs : ∀ p t, step ⟨l,p,bits++t⟩ = ⟨r,bits.reverse++p,t⟩) :
    Reads l bits r := by
  intro p t
  let s : Cursor := ⟨l,p,bits++t⟩
  have live : reader.more s = true := by simp [reader,s,go]
  have path : Trip reader s ⟨r,bits.reverse++p,t⟩ 1 ((encode s).length+16) := by
    apply Trip.one live trivial (hs p t) (Nat.le_add_right ..)
    rw [← hs p t]
    exact growth _
  exact path.mono hn (Nat.add_le_add_left (by omega) _)

theorem skip (k : List Need) (bit : Bool) : Reads (.skip::k) [bit] k :=
  single _ _ _ (by simp) le_rfl (fun _ _ => rfl)

theorem tag (k : List Need) (x y : Bool) : Reads (.node::k) [x,y] (node x y k) :=
  single _ _ _ (by simp) (by simp) (fun _ _ => rfl)

theorem header (k : List Need) (n : ℕ) :
    Reads (.field::k) (Wire.unary n) (List.replicate n .skip ++ k) := by
  induction n generalizing k with
  | zero => exact single _ [false] _ (by simp) le_rfl (fun _ _ => rfl)
  | succ n ih =>
    have one : Reads (.field::k) [true] (.field::.skip::k) :=
      single _ _ _ (by simp) le_rfl (fun _ _ => rfl)
    have tail := one.chain (ih (.skip::k))
    rw [show Wire.unary (n+1) = [true] ++ Wire.unary n from by
      simp [Wire.unary,List.replicate_succ]]
    rw [List.replicate_succ', List.append_assoc]
    exact tail

theorem digits (k : List Need) (t : W) :
    Reads (List.replicate t.length .skip ++ k) t k := by
  induction t with
  | nil =>
    intro p u
    exact Trip.nil (by simp [reader])
  | cons x t ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append]
    exact (skip _ x).chain ih

theorem number (k : List Need) (n : ℕ) : Reads (.field::k) (Wire.natCodec.put n) k := by
  have len (d x : ℕ) : (Wire.fixed d x).length = d := by
    induction d generalizing x with
    | zero => rfl
    | succ d ih => simp [Wire.fixed,ih]
  have low := digits k (Wire.fixed (Bits.bitLength n) n)
  rw [len] at low
  exact (header k _).chain low

theorem word (k : List Need) (x : D) : Reads (.node::k) x.tape k := by
  induction x generalizing k with
  | nil => exact tag k false false
  | pair x y ix iy => exact (tag k false true).chain ((ix (.node::k)).chain (iy k))
  | nat n => exact (tag k true false).chain (number k n)
  | rat q => exact (tag k true true).chain ((skip _ (decide (q.num < 0))).chain
      ((number (.field::k) q.num.natAbs).chain (number k q.den)))

theorem split_word {Γ : World} {x : Γ.I → D} {t : Γ.I → W}
    (h : Works Γ (fun i => (x i).tape ++ t i)) :
    Works Γ (fun i => (x i).tape) ∧ Works Γ t := by
  let start := fun i => Cursor.mk [.node] [] ((x i).tape ++ t i)
  let finish := fun i => Cursor.mk [] (x i).tape.reverse (t i)
  have init : Works Γ (fun i => reader.encode (start i)) :=
    (Works.const (token .node)).pair ((Works.const []).pair h)
  have cost : Fits Γ (fun i => (x i).tape.length) :=
    h.short.mono (fun i => by rw [List.length_append]; omega)
  have trace (i) : Trip reader (start i) (finish i) (x i).tape.length
      ((encode (start i)).length + 16*(x i).tape.length) := by
    simpa only [List.append_nil] using word [] (x i) [] (t i)
  have parsed := computable.run cost (init.short.add (cost.scale 16)) trace (fun _ => rfl) init
  change Works Γ (fun i => pack [] (pack (x i).tape.reverse (t i))) at parsed
  exact ⟨parsed.snd.fst.rev.congr fun _ => List.reverse_reverse _, parsed.snd.snd⟩

end KSum.BT.One.Control.Reader

namespace KSum.BT

def D.isPair : D → Bool
  | .pair _ _ => true
  | _ => false

namespace One

/-- The only input needed from the arithmetic library. No looping
instruction or source evaluation is included in the interface. -/
def Control.Operators : Prop :=
  ∀ (op : Op) {Γ : World} (x : Γ.I → D), Works Γ (fun i => (x i).tape) →
    Works Γ (fun i => (op.run (x i)).1.tape)

namespace Works

variable {Γ : World} {x y : Γ.I → D}

theorem dpair (h : Works Γ (fun i => (x i).tape)) (k : Works Γ (fun i => (y i).tape)) :
    Works Γ (fun i => (D.pair (x i) (y i)).tape) :=
  ((h.append k).push true).push false

theorem dtest (h : Works Γ (fun i => (x i).tape)) :
    Works Γ (fun i => [(x i).test]) :=
  (h.head.bor h.pop.head).congr fun i => by cases x i <;> rfl

theorem isPair (h : Works Γ (fun i => (x i).tape)) :
    Works Γ (fun i => [(x i).isPair]) :=
  (h.head.bnot.band h.pop.head).congr fun i => by cases x i <;> rfl

/-- The pair delimiter is implicit. The first child is split by the
debt scanner. Both children of a nonpair have the source default nil. -/
theorem children (h : Works Γ (fun i => (x i).tape)) :
    Works Γ (fun i => (x i).head.tape) ∧ Works Γ (fun i => (x i).tail.tape) := by
  apply Control.Reader.split_word
  exact (h.isPair.cond h.pop.pop (Works.const (D.nil.tape ++ D.nil.tape))).congr
    fun i => by cases x i <;> rfl

theorem dhead (h : Works Γ (fun i => (x i).tape)) :
    Works Γ (fun i => (x i).head.tape) := h.children.1

theorem dtail (h : Works Γ (fun i => (x i).tape)) :
    Works Γ (fun i => (x i).tail.tape) := h.children.2

theorem counter (h : Works Γ (fun i => (x i).tape)) :
    Works Γ (fun i => (D.nat (x i).num).tape) :=
  ((h.head.band h.pop.head.bnot).cond h (Works.const (D.nat 0).tape)).congr
    fun i => by cases x i <;> rfl

end Works
end One
end KSum.BT

/-! Scalar instructions are implemented on words. Malformed data at a
projection uses the same default as the source interpreter. -/
namespace KSum.BT.One
open WordOps

namespace Works
variable {Γ : World} {x : Γ.I → D} {a b : Γ.I → ℕ}
    {p q : Γ.I → ℚ} {d : Γ.I → Bool}

theorem dnat (h : Works Γ (fun i => (a i).bits)) :
    Works Γ (fun i => (D.nat (a i)).tape) := (h.writeNat.push false).push true

theorem flag (h : Works Γ (fun i => [d i])) : Works Γ (fun i => (D.flag (d i)).tape) :=
  (h.cond (const (D.flag true).tape) (const (D.flag false).tape)).congr
    fun i => by cases d i <;> rfl

theorem number (h : Works Γ (fun i => (x i).tape)) :
    Works Γ (fun i => (x i).num.bits) := readNat h.counter.pop.pop

theorem fraction (h : Works Γ (fun i => (x i).tape)) :
    Fraction Γ (fun i => (x i).frac) :=
  Fraction.read (((h.head.band h.pop.head).cond h (const (D.rat 0).tape)).congr
    fun i => by cases x i <;> rfl)

theorem nat (o : NatOp) (ha : Works Γ (fun i => (a i).bits))
    (hb : Works Γ (fun i => (b i).bits)) :
    Works Γ (fun i => (o.eval (a i) (b i)).bits) := by
  cases o with
  | add => exact ha.nadd hb
  | sub => exact ha.nsub hb
  | mul => exact ha.nmul hb
  | div => exact ha.ndiv hb
  | mod => exact ha.nmod hb
  | min => exact ha.nmin hb
  | max => exact ha.nmax hb
  | gcd => exact ha.ngcd hb

theorem testNat (o : NatCmp) (ha : Works Γ (fun i => (a i).bits))
    (hb : Works Γ (fun i => (b i).bits)) :
    Works Γ (fun i => [o.eval (a i) (b i)]) := by
  cases o with
  | le => exact ha.nle hb
  | lt => exact ha.nlt hb
  | eq => exact ha.nequal hb

theorem rat (o : RatOp) (hp : Fraction Γ p) (hq : Fraction Γ q) :
    Fraction Γ (fun i => o.eval (p i) (q i)) := by
  cases o with
  | add => exact hp.add hq
  | sub => exact hp.sub hq
  | mul => exact hp.mul hq
  | div => exact hp.div hq

theorem testRat (o : RatCmp) (hp : Fraction Γ p) (hq : Fraction Γ q) :
    Works Γ (fun i => [o.eval (p i) (q i)]) := by
  cases o with
  | le => exact hp.le hq
  | lt => exact hp.lt hq
  | eq => exact hp.eqTest hq

end Works

theorem operators : Control.Operators := by
  intro o Γ x h
  cases o with
  | fst => exact h.dhead
  | snd => exact h.dtail
  | test => exact h.dtest.flag
  | same => exact (h.dhead.equal h.dtail).flag
  | lex => exact (h.dhead.lex h.dtail).flag
  | natural op => exact (Works.nat op h.dhead.number h.dtail.number).dnat.congr fun _ => by simp only [Op.run,runNat_fst]
  | rational op => exact (Works.rat op h.dhead.fraction h.dtail.fraction).write.congr fun _ => by simp only [Op.run,runRat_fst]
  | testN op => exact (Works.testNat op h.dhead.number h.dtail.number).flag.congr fun _ => by simp only [Op.run,cmpNat_fst]
  | testQ op => exact (Works.testRat op h.dhead.fraction h.dtail.fraction).flag.congr fun _ => by simp only [Op.run,cmpRat_fst]
  | cast => exact (Fraction.ofNat h.number).write.congr fun _ => by simp only [Op.run,ofNat_fst]
  | numerator => exact h.fraction.num.mag.dnat
  | denominator => exact h.fraction.den.dnat
  | negative => exact h.fraction.num.negative.flag
  | bits => exact h.number.nbits.dnat

end KSum.BT.One

/-!
# Linear binary encoding of the actual continuation stack

Only the leading frame is escaped at a push. The old stack is always a
suffix, so nested calls do not produce exponential duplication. The
register and saved values are the original D.tape words.
-/

namespace KSum.BT.One.Control
open KSum.BT.Machine

def tagID : Tag → ℕ
  | .call => 0
  | .second => 1
  | .pack => 2
  | .branch => 3
  | .spine => 4
  | .times => 5
  | .feed => 6
  | .post => 7
  | .right => 8
  | .join => 9

theorem tag_inj : Function.Injective tagID := by
  intro a b
  cases a <;> cases b <;> simp [tagID]

def mark (c : Tag × ℕ) : W := (D.pair (.nat (tagID c.1)) (.nat c.2)).tape

theorem mark_inj : Function.Injective mark := by
  intro a b e
  obtain ⟨h,k⟩ := D.pair.inj (D.tape_injective e)
  exact Prod.ext (tag_inj (D.nat.inj h)) (D.nat.inj k)

def key (f : Frame) := (f.tag, f.pc)
def cell (f : Frame) := pack (mark (key f)) f.saved.tape
def pile : List Frame → W
  | [] => []
  | f::l => pack (cell f) (pile l)

def reprState (s : State) := pack s.acc.tape (pile s.stack)
def more (s : State) := !s.stack.isEmpty
def transition (m : Bank) : State → State
  | ⟨x,[]⟩ => ⟨x,[]⟩
  | ⟨x,f::k⟩ => commit (fire m f x) k

def cpu (m : Bank) : Device State := ⟨reprState,more,transition m,Live m⟩

variable {m : Bank} {s t : State} {n b : ℕ}

private theorem mark_length {f : Frame} (h : f.pc < m.length) :
    (mark (key f)).length ≤ 30 + 2*m.length := by
  have ha := bitLength_le (tagID f.tag)
  have hb := bitLength_le f.pc
  have hc : tagID f.tag ≤ 9 := by cases f.tag <;> decide
  simp only [mark, key, D.tape_length, D.width_pair, D.width_nat]
  omega

theorem state_bound (hs : Live m s) (hb : volume s ≤ b) :
    (reprState s).length ≤ (128+8*m.length)*(b+1) := by
  let a := 128+8*m.length
  have aux (l : List Frame) (h : ∀ f ∈ l, f.pc < m.length) :
      (pile l).length ≤ a * load l := by
    induction l with
    | nil => simp [pile,load]
    | cons f l ih =>
      obtain ⟨hf,hl⟩ := List.forall_mem_cons.mp h
      have previous := ih hl
      have hm := mark_length hf
      have grow : 2 * f.saved.width ≤ a * f.saved.width :=
        Nat.mul_le_mul_right _ (by unfold a; omega)
      rw [pile, length_pack, cell, length_pack, D.tape_length,
        show load (f::l) = 1+f.saved.width + load l from rfl,
        Nat.mul_add a, Nat.mul_add a, Nat.mul_one]
      unfold a at *
      omega
  have old := aux s.stack hs
  have reg : 2*s.acc.width ≤ a*s.acc.width := Nat.mul_le_mul_right _ (by unfold a; omega)
  have bound := Nat.mul_le_mul_left a hb
  rw [volume, Nat.mul_add] at bound
  change (reprState s).length ≤ a * (b+1)
  rw [reprState, length_pack, D.tape_length, Nat.mul_succ]
  have : 0 < a := by unfold a; omega
  omega

theorem path_trip (path : Path m s t n) (halt : Live m t) (hb : volume s + n ≤ b) :
    Trip (cpu m) s t n ((128+8*m.length)*(b+1)) := by
  induction path with
  | empty =>
    exact Trip.nil (state_bound halt (by omega))
  | tick f x k y live ok =>
    have hs := (Path.tick _ _ _ _ live ok).live halt
    have done := state_bound halt ((growth _ _ _ _).trans hb)
    have hs' := state_bound hs (show volume ⟨x,f::k⟩ ≤ b by omega)
    have hit : (cpu m).step ⟨x,f::k⟩ = commit y k := by
      change commit (fire m f x) k = _
      rw [ok]
    exact (Trip.one (d := cpu m) (s := ⟨x,f::k⟩) rfl hs hit hs' done).mono
      (by unfold traffic; omega) le_rfl
  | trans l q il iq =>
    have hv := l.volume_le
    exact (il (q.live halt) (by omega)).chain (iq halt (by omega)) le_rfl le_rfl le_rfl

def controlLimit (p : Code) (x : D) :=
  (128+8*(compile p).length)*(65*(p.run x).2+3+1)

theorem compiled_trip (p : Code) (x : D) :
    Trip (cpu (compile p)) (start x) (stop (p.run x).1)
      (64*(p.run x).2) (controlLimit p x) := by
  obtain ⟨n, path, small⟩ := simulate p x
  have fin : Live (compile p) (stop (p.run x).1) := by simp [Live,stop]
  have h : volume (start x) + n ≤ 65*(p.run x).2 + 3 := by
    have := Code.overhead p x
    simp only [volume, start, load, call, D.width_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    omega
  exact (path_trip path fin h).mono small le_rfl

end KSum.BT.One.Control

/-!
# Uniform bit programs for individual instructions

The only external program family is that for the fixed scalar operations.
The branches of the controller inspect tags or one finite control address.
All data rearrangement passes through the D.tape prefix parser.
-/

namespace KSum.BT.One.Control
open KSum.BT.Machine

variable {Γ : World} {x a : Γ.I → D} {k : Γ.I → List Frame}

private theorem save (t : Tag) (pc : ℕ) (ha : Works Γ (fun i => (a i).tape))
    (hk : Works Γ (fun i => pile (k i))) :
    Works Γ (fun i => pile (⟨t,pc,a i⟩ :: k i)) :=
  ((Works.const (mark (t,pc))).pair ha).pair hk

private theorem pushCall (pc : ℕ) (hk : Works Γ (fun i => pile (k i))) :
    Works Γ (fun i => pile (call pc :: k i)) :=
  save .call pc (a := fun _ => .nil) (Works.const _) hk

private theorem start_instruction (ops : Operators) (pc : ℕ) (w : Inst)
    (hx : Works Γ (fun i => (x i).tape)) (hk : Works Γ (fun i => pile (k i))) :
    Works Γ (fun i => reprState (commit (enter pc (x i) w) (k i))) := by
  cases w with
  | copy => exact hx.pair hk
  | lit y => exact (Works.const y.tape).pair hk
  | atom op => exact (ops op _ hx).pair hk
  | seq u v => exact hx.pair (pushCall u (pushCall v hk))
  | both u v => exact hx.pair (pushCall u (save .second v hx hk))
  | fork c _ _ => exact hx.pair (pushCall c (save .branch pc hx hk))
  | fold u =>
    exact hx.dtail.dtail.pair (save .spine u (hx.dhead.dpair hx.dtail.dhead) hk)
  | iter u =>
    exact hx.dtail.dtail.counter.pair (save .times u (hx.dhead.dpair hx.dtail.dhead) hk)
  | descend _ _ => exact hx.dtail.pair (save .post pc hx.dhead hk)

private theorem list_instruction (pc : ℕ) (ha : Works Γ (fun i => (a i).tape))
    (hx : Works Γ (fun i => (x i).tape)) (hk : Works Γ (fun i => pile (k i))) :
    Works Γ (fun i => reprState (commit (spineStep pc (a i) (x i)) (k i))) := by
  have rest := save .feed pc (ha.dhead.dpair hx.dhead) hk
  have yes := hx.dtail.pair (save .spine pc ha rest)
  exact (hx.isPair.cond yes (ha.dtail.pair hk)).congr fun i => by cases x i <;> rfl

private theorem predecessor (ops : Operators) (hx : Works Γ (fun i => (x i).tape)) :
    Works Γ (fun i => (D.nat ((x i).num - 1)).tape) := by
  have one : Works Γ (fun _ => (D.nat 1).tape) := Works.const _
  refine (ops (.natural .sub) _ (hx.counter.dpair one)).congr ?_
  intro i
  simp only [Op.run,D.head,D.tail,D.num,WordOps.runNat_fst,WordOps.NatOp.eval]

private theorem iteration_instruction (ops : Operators) (pc : ℕ)
    (ha : Works Γ (fun i => (a i).tape)) (hx : Works Γ (fun i => (x i).tape))
    (hk : Works Γ (fun i => pile (k i))) :
    Works Γ (fun i => reprState (commit (timesStep pc (a i) (x i).num) (k i))) := by
  have j := predecessor ops hx
  have rest := save .feed pc (ha.dhead.dpair j) hk
  have more := j.pair (save .times pc ha rest)
  have stop := hx.counter.equal (Works.const (D.nat 0).tape)
  refine (Works.ite stop (ha.dtail.pair hk) more).congr ?_
  intro i
  cases (x i).num with
  | zero => rw [ite_eq_left rfl]; rfl
  | succ n =>
    have ne : (D.nat (n+1)).tape ≠ (D.nat 0).tape :=
      fun eq => Nat.succ_ne_zero n (D.nat.inj (D.tape_injective eq))
    rw [ite_eq_right ne]
    rfl

private theorem tree_instruction (pc u : ℕ) (ha : Works Γ (fun i => (a i).tape))
    (hx : Works Γ (fun i => (x i).tape)) (hk : Works Γ (fun i => pile (k i))) :
    Works Γ (fun i => reprState (commit (postStep pc u (a i) (x i)) (k i))) := by
  have saveRight := save .right pc (ha.dpair (hx.dhead.dpair hx.dtail.dtail)) hk
  have yes := hx.dtail.dhead.pair (save .post pc ha saveRight)
  have no := (ha.dpair hx.dhead).pair (pushCall u hk)
  refine ((hx.isPair.band hx.dtail.isPair).cond yes no).congr ?_
  intro i
  cases x i with
  | pair _ r => cases r <;> rfl
  | _ => rfl

/-- For fixed control and instruction, the continuation and all register
inputs may still vary freely across instances. -/
theorem instruction (ops : Operators) (tag : Tag) (pc : ℕ) (w : Inst)
    (ha : Works Γ (fun i => (a i).tape)) (hx : Works Γ (fun i => (x i).tape))
    (hk : Works Γ (fun i => pile (k i))) :
    Works Γ (fun i => reprState (commit (resume ⟨tag,pc,a i⟩ w (x i)) (k i))) := by
  have fallback := (Works.const D.nil.tape).pair hk
  cases tag with
  | call => exact start_instruction ops pc w hx hk
  | second => exact ha.pair (pushCall pc (save .pack pc hx hk))
  | pack => exact (ha.dpair hx).pair hk
  | branch =>
    cases w with
    | fork _ u v =>
      refine (hx.dtest.cond (ha.pair (pushCall u hk)) (ha.pair (pushCall v hk))).congr ?_
      intro i
      simp only [resume]
      split <;> rfl
    | _ => exact fallback
  | spine => exact list_instruction pc ha hx hk
  | times => exact iteration_instruction ops pc ha hx hk
  | feed => exact (ha.dhead.dpair (ha.dtail.dpair hx)).pair (pushCall pc hk)
  | post =>
    cases w with
    | descend u _ => exact tree_instruction pc u ha hx hk
    | _ => exact fallback
  | right =>
    cases w with
    | descend _ v =>
      have tail := save .join v (ha.dhead.dpair (ha.dtail.dhead.dpair hx)) hk
      exact ha.dtail.dtail.pair (save .post pc ha.dhead tail)
    | _ => exact fallback
  | join =>
    exact (ha.dhead.dpair (ha.dtail.dhead.dpair (ha.dtail.dtail.dpair hx))).pair
      (pushCall pc hk)

end KSum.BT.One.Control

/-!
# Eliminating the static bank and simulating a closed source program

A finite case distinction is compiled once for all rounds. Its inputs
are exactly a tag, an address, the saved bits, the register and the
untouched suffix. The control alphabet is independent of the data.
-/

namespace KSum.BT.One.Control
open KSum.BT.Machine

private theorem dispatch (ops : Operators) (m : Bank)
    (ls : List (Tag × ℕ)) {Γ : World} (f : Γ.I → Frame) (x : Γ.I → D) (k : Γ.I → List Frame)
    (hf : Works Γ (fun i => mark (key (f i))))
    (ha : Works Γ (fun i => (f i).saved.tape))
    (hx : Works Γ (fun i => (x i).tape)) (hk : Works Γ (fun i => pile (k i)))
    (live : ∀ i, key (f i) ∈ ls) :
    Works Γ (fun i => reprState (commit (fire m (f i) (x i)) (k i))) := by
  induction ls generalizing Γ with
  | nil =>
    exact (Works.const []).congr fun i => (List.not_mem_nil (live i)).elim
  | cons a ls ih =>
    refine Works.piecewise (fun i => mark (key (f i)) = mark a)
      (hf.equal (Works.const _)) ?_ ?_
    · intro Δ u eq
      have run := instruction ops a.1 a.2 (m[a.2]?.getD .copy) (ha.via u) (hx.via u) (hk.via u)
      refine run.congr ?_
      intro i
      have same := mark_inj (eq i)
      have tag : (f (u i)).tag = a.1 := congrArg Prod.fst same
      have pc : (f (u i)).pc = a.2 := congrArg Prod.snd same
      rw [← tag, ← pc]
      rfl
    · intro Δ u ne
      refine ih (fun i => f (u i)) (fun i => x (u i)) (fun i => k (u i))
        (hf.via u) (ha.via u) (hx.via u) (hk.via u) ?_
      exact fun i => (List.mem_cons.mp (live (u i))).resolve_left
        (fun he => ne i (congrArg mark he))

private def top (s : State) := s.stack.headD (call 0)

private theorem split_stack {s : State} (h : more s = true) :
    s.stack = top s :: s.stack.tail := by
  unfold top
  cases eq : s.stack with
  | nil => simp [more,eq] at h
  | cons => rfl

theorem control_program (ops : Operators) (m : Bank) : Computable (cpu m) := by
  constructor
  · intro Δ x h
    change Works Δ (fun i => pack (x i).acc.tape (pile (x i).stack)) at h
    refine h.snd.empty.bnot.congr ?_
    intro i
    change [!(pile (x i).stack).isEmpty] = [!(x i).stack.isEmpty]
    cases (x i).stack with
    | nil => rfl
    | cons f k =>
      have hne : pile (f::k) ≠ [] := by
        intro he
        have := congrArg List.length he
        rw [pile, length_pack, List.length_nil] at this
        omega
      simp [hne]
  · intro Δ x h hm ok
    change Works Δ (fun i => pack (x i).acc.tape (pile (x i).stack)) at h
    have ctx : Works Δ (fun i => pack (pack (mark (key (top (x i)))) (top (x i)).saved.tape)
        (pile (x i).stack.tail)) := by
      refine h.snd.congr fun i => ?_
      exact congrArg pile (split_stack (s := x i) (hm i))
    have alive (i) : key (top (x i)) ∈ controls m := by
      have atTop : top (x i) ∈ (x i).stack := by
        exact (split_stack (s := x i) (hm i)).symm ▸ List.mem_cons_self
      exact Live.control (ok i) atTop
    have run := dispatch ops m (controls m) (fun i => top (x i)) (fun i => (x i).acc)
      (fun i => (x i).stack.tail) ctx.fst.fst ctx.fst.snd h.fst ctx.snd alive
    refine run.congr ?_
    intro i
    have he : x i = State.mk (x i).acc (top (x i) :: (x i).stack.tail) :=
      congrArg (State.mk (x i).acc) (split_stack (s := x i) (hm i))
    exact congrArg (fun s => reprState (transition m s)) he.symm

/-- Simulation with a polynomial bound on actual source cost. The
existence of the trajectory follows from the source program itself. -/
theorem source (ops : Operators) {Γ : World} (p : Code) {x : Γ.I → D}
    (h : Works Γ (fun i => (x i).tape))
    (cost : Fits Γ (fun i => (p.run (x i)).2)) :
    Works Γ (fun i => (p.run (x i)).1.tape) := by
  have cap : Fits Γ (fun i => controlLimit p (x i)) :=
    (((cost.scale 65).plus 3).plus 1).scale _
  have init : Works Γ (fun i => (cpu (compile p)).encode (start (x i))) :=
    h.pair (Works.const (pile [call 0]))
  have run := (control_program ops (compile p)).run (cost.scale 64) cap
    (fun i => compiled_trip p (x i)) (fun _ => rfl) init
  change Works Γ (fun i => pack (p.run (x i)).1.tape []) at run
  exact run.fst

end KSum.BT.One.Control

/-!
# Passing between raw bit strings and lists of encoded booleans

The input encoder uses a right fold. The output decoder scans the
encoded list until the nil tag, maintaining the emitted bits in reverse
order. Neither procedure receives a decoded string as input.
-/

namespace KSum.BT.One.Control

theorem expanded_length (s : W) : (put s).tape.length ≤ 8*s.length+2 := by
  rw [D.tape_length]
  exact (size_list s 6 (fun x _ => D.width_flag x)).trans (by omega)

variable {Γ : World} {s : Γ.I → W}

theorem frame_bits (h : Works Γ s) : Works Γ (fun i => (put (s i)).tape) := by
  have same (t : W) : t.foldr List.cons [] = t := by
    induction t with
    | nil => rfl
    | cons b t ih => simp only [List.foldr_cons,ih]
  refine (h.foldr (fun _ (u : W) => (put u).tape) (fun _ => []) (fun _ => List.cons)
    (Works.const _) ?_ ?_).congr (fun i => by rw [same])
  · refine ⟨_,(h.short.scale 8).plus 2,?_⟩
    intro i t ht
    rw [same]
    exact (expanded_length _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht.length_le) _)
  · intro Δ u b v hb hv _
    have bit : Works Δ (fun i => (put (b i)).tape) :=
      (hb.cond (Works.const (put true).tape) (Works.const (put false).tape)).congr
        fun i => by cases b i <;> rfl
    exact bit.dpair hv

theorem unframe_bits (h : Works Γ (fun i => (put (s i)).tape)) : Works Γ s := by
  have len : Short Γ s :=
    h.short.mono fun i => by rw [D.tape_length]; exact size_length _
  let reg := fun i j => pack (put ((s i).drop j)).tape ((s i).take j).reverse
  have cap : Works.Register Γ (fun i => (s i).length) reg := by
    refine ⟨_,(len.scale 17).plus 5,?_⟩
    intro i j _
    have upper := expanded_length ((s i).drop j)
    dsimp only [reg]
    rw [length_pack,List.length_reverse,List.length_take]
    rw [List.length_drop] at upper
    omega
  have start : Works Γ (fun i => reg i 0) := h.pair (Works.const [])
  have run : Works Γ (fun i => reg i (s i).length) := by
    refine Works.loopBy len reg start cap ?_ ?_
    · intro Δ u j _ hz
      have tail : Works Δ (fun i => (put ((s (u i)).drop (j i))).tape) := hz.fst
      refine tail.dtest.congr ?_
      intro i
      by_cases lt : j i < (s (u i)).length
      · rw [List.drop_eq_getElem_cons lt, decide_eq_true lt]
        rfl
      · rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt lt), decide_eq_false lt]
        rfl
    · intro Δ u j hj hz
      have tail : Works Δ (fun i => (put ((s (u i)).drop (j i))).tape) := hz.fst
      refine (tail.dtail.pair (tail.dhead.dtest.cons hz.snd)).congr ?_
      intro i
      dsimp only [reg]
      rw [List.drop_eq_getElem_cons (hj i), List.take_succ_eq_append_getElem (hj i),
        List.reverse_append,List.reverse_singleton,List.singleton_append]
      exact congrArg (fun b => pack _ (b :: ((s (u i)).take (j i)).reverse)) (D.flag_test _)
  exact run.snd.rev.congr fun i => by simp only [List.take_length,List.reverse_reverse]

end KSum.BT.One.Control
