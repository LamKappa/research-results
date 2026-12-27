import Candidate.StaticBits
import Candidate.Faithful
import Candidate.RawOutput

/-! A uniform bit-level interface for stand-alone auxiliary theorems.
Use the native prefix-free tree code, not an input carrying a solution. -/
namespace Offline2087.Auxiliary
open OnlineRTSP OnlineRTSP.Stack OnlineRTSP.Bit

def relay := Code.seq (.put .buf false) (.seq (.put .ctr true) (.seq rawRead (unwind true)))
def count (b : Bits) := 1+(1+(5*b.length+3+unwindTime true b))
theorem relay_ok (b : Bits) :
    Steps relay (initStore b) (count b) ⟨[],[],[],[],b⟩ := by
  have k := unwind_full true b
  simp only [putRaw,ite_true,List.append_nil] at k
  exact .seq (.put _ _ _) (.seq (.put _ _ _) (.seq (raw_read b [false]) k))
theorem count_bound (b : Bits) : count b≤11*b.length+6 := by
  have := unwind_bound true b;unfold count;omega

def Implements {I : Type} (x y : I → Expr) : Prop :=
  ∃ (m : Machine) (p : Poly), ∀ i, ∃ t,
    m.Sends (pack (x i)) t (pack (y i)) ∧ t≤p.atN (pack (x i)).length

theorem implements {I : Type} {x y : I → Expr} (h : PT (fun i => weight (x i)) x y) :
    Implements x y := by
  obtain ⟨c,p,t⟩ := h
  refine ⟨emit (.seq c relay),11*p+7,?_⟩
  intro i
  obtain ⟨u,w,k⟩ := t i
  have run := w [] [] [] [] []
  simp only [List.append_nil] at run
  have first : Steps c (initStore (pack (x i))) u (initStore (pack (y i))) := run
  refine ⟨_,emit_sends (.seq first (relay_ok _)),?_⟩
  change u+count (pack (y i))+1≤11*p.atN (pack (x i)).length+7
  change weight (x i)+weight (y i)+u≤p.atN (weight (x i)) at k
  unfold weight at k
  have := count_bound (pack (y i))
  omega

variable {I : Type} {A B : I → Type} [∀ i, Codec (A i)] [∀ i, Codec (B i)]
def bytes (x : ∀ i, A i) := fun i => encode (x i)
def size (x : ∀ i, A i) := fun i => weight (encode (x i))

theorem read (x : ∀ i, A i) : Calc (size x) (bytes x) x := PT.id (Bounded.base _)

theorem certified {x : ∀ i, A i} {y : ∀ i, B i} (h : Calc (size x) (bytes x) y) :
    Implements (bytes x) (bytes y) := implements h

theorem unique {A : Type} [Codec A] [Faithful A] (x y : A)
    (e : pack (encode x)=pack (encode y)) : x=y :=
  Faithful.inj (pack_decodes (a:=[]) (b:=[]) (by simpa using e)).1
end Offline2087.Auxiliary
