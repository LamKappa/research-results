import RealT4.Clock
import RealT4.BankStep

/-! Common machine resources. Static control is fixed before the input.
Allow 512 labels per node and include even inactive natural literals. -/
noncomputable section
namespace RealT4.Ram
open Machine Machine.Phys

def literal : Op → ℕ
  | .lit n => n
  | _ => 0

def staticSize : Block → ℕ
  | .atom op => 512 + literal op
  | .one op a => 512 + literal op + staticSize a
  | .two op a b => 512 + literal op + staticSize a + staticSize b
  | .test a b c | .count a b c => 512 + staticSize a + staticSize b + staticSize c
  | .thenDo a b | .keep a b => 512 + staticSize a + staticSize b
  | .walk a => 512 + staticSize a

/-- In addition to the scalar/address cap, reserve space for the fixed
driver labels and scratch registers, input/output cursors, stack pointer
and their scaled offsets. The sign of an integer is a tag. -/
def Addressable (fixed M t w : ℕ) : Prop :=
  fixed + 4096 + M + 16*t < 2^w

theorem reserve (fixed e M t : ℕ) (h : M ≤ 2^e) (ht : t ≤ 512*M) :
    Addressable fixed M t (e+fixed+16) := by
  have h₁ : fixed+1 ≤ 2^fixed := Nat.lt_two_pow_self
  have h₂ : 1 ≤ 2^e := Nat.one_le_pow _ _ (by decide)
  have h₃ : fixed+1 ≤ 2^e*2^fixed :=
    h₁.trans (Nat.le_mul_of_pos_left _ h₂)
  have h₄ : M ≤ 2^e*2^fixed :=
    h.trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [Addressable,pow_add,pow_add]
  omega

/-- A common bank and instruction contract, used at each of the endpoints. -/
structure Hardware : Prop where
  get : ∀ H p, fetch (banks H p) = H.mem p
  put : ∀ H c p, banks (H.push c) p = if p=H.next then fields c else banks H p
  words : ∀ {M H p}, Fits M H → p < H.next →
    (banks H p).a ≤ M ∧ (banks H p).b ≤ M
  zero : ∀ i, Arith.div.act i 0 = 0 ∧ Arith.mod.act i 0 = i
  bankStep : ∀ op H i j, act op H i j =
    commit H (operate i j (fetch (banks H i)) (fetch (banks H j)) op)
  localOp : ∀ op H i j, Ext H (act op H i j).heap 1 ∧ (act op H i j).cost = 1
  stack : ∀ {M a H p J q t d}, Steps M a H p J q t d → 6*d ≤ t
  functional : ∀ {M a H p J q t d}, Steps M a H p J q t d →
    ∀ {N K j u e}, Steps N a H p K j u e → J = K ∧ q = j ∧ t = u ∧ d = e

theorem hardware : Hardware :=
  ⟨read,write,Fits.short,zeroDivisor,two_reads,act_shape,Steps.stack,Steps.unique⟩

/-- A field count for a run with output returned by pointer. The source
and its stream may coexist. Their four fields each are charged separately.
Use the high-water marks certified by Load and Core. -/
def storage (d : Data) (v : Out) (inputFrames cpuFrames : ℕ) :=
  8*d.cells + 4*v.heap.next + 4*inputFrames + 6*cpuFrames + 64

theorem storage_bound {M a d v t} (r : Invoke M a d v t) :
    ∃ (o : Out) (l k i j : ℕ), Ports.Transfer M d Heap.empty o.heap o.ptr l i ∧
      Steps M (.go a) o.heap o.ptr v.heap v.ptr k j ∧ t = l+k ∧
      4*i ≤ l ∧ storage d v i j ≤ 12*t + 4*v.heap.next + 64 := by
  obtain ⟨o,l,k,⟨h,i,hi,w⟩,⟨_,_,_,_,j,s,hj⟩,rfl⟩ := r
  simp only [Ports.feed_length,List.length_nil,Nat.add_zero] at h
  exact ⟨o,l,k,i,j,w,s,rfl,hi,by unfold storage; omega⟩

end RealT4.Ram
