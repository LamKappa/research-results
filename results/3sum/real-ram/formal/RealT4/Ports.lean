import RealT4.Main
import RealT4.Loader

/-!
RAM costs of the two nested fair-bit loops and of answer serialization.
Clock, stack peak and legality proofs are indices of the semantics. The
operands of the loops are the header words and the moving bit cursor.
-/
noncomputable section
namespace RealT4.Ports
open Machine Machine.Phys Fresh Board

variable {X : Type} [Fmt X] {M : ℕ} {H : Heap}

/-- Read a bit, advance the cursor, allocate its cell. -/
def sample := 1 + 1 + put

/-- Compare, branch and (on entry to the body) decrement a loop word. -/
def test := 1 + 1
def step := test + 1

/-- `none` reads a word of bits. `some h` reads a list of h-bit words.
Indices give remaining count, incoming cursor/heap, outgoing cursor/heap,
return pointer, bank-operation count and maximum stack depth. In the bit
rule the read address is exactly p and the continuation receives p+1. -/
inductive Generate (M : ℕ) (r : Stream) :
    Option ℕ → ℕ → ℕ → Heap → ℕ → Heap → ℕ → ℕ → ℕ → Prop
  | halt {z p H} : p ≤ M → Fit M (H.push .nil) →
      Generate M r z 0 p H p (H.push .nil) H.next (test + put) 1
  | bit {n p H q J j t a} : n+1 ≤ M → p+1 ≤ M → Fit M (H.push (.flag (r p))) →
      Generate M r none n (p+1) (H.push (.flag (r p))) q J j t a →
      Fit M (J.push (.pair H.next j)) →
      Generate M r none (n+1) p H q (J.push (.pair H.next j)) J.next
        (step + sample + call + t + put) (a+1)
  | row {h n p H u I i q J j k t a b} : h ≤ M → n+1 ≤ M →
      Generate M r none h p H u I i k a →
      Generate M r (some h) n u I q J j t b →
      Fit M (J.push (.pair i j)) →
      Generate M r (some h) (n+1) p H q (J.push (.pair i j)) J.next
        (step + call + k + call + t + put) (max a b + 1)

theorem Generate.stack {r z n p H q J j t a} (s : Generate M r z n p H q J j t a) :
    4*a ≤ t := by
  induction s <;> simp only [test,step,sample,call,put] at * <;> omega

/-- The exact cursor advance follows from the bit rule. It is bounded
both by the short-word limit and by elapsed time. -/
theorem Generate.cursor {r z n p H q J j t a} (s : Generate M r z n p H q J j t a) :
    q = p + z.getD 1 * n ∧ p ≤ q ∧ q ≤ M ∧ q ≤ p+t := by
  induction s <;>
    simp only [Option.getD,Nat.mul_zero,Nat.mul_succ,one_mul,sample,step,test,call,put] at * <;>
    omega

def wordTime : ℕ → ℕ
  | 0 => test + put
  | n+1 => step + sample + call + wordTime n + put

def tapeTime (h : ℕ) : ℕ → ℕ
  | 0 => test + put
  | n+1 => step + call + wordTime h + call + tapeTime h n + put

def Produced (M : ℕ) (r : Stream) (z : Option ℕ) (n p : ℕ) (H : Heap)
    (v : Generated) (t : ℕ) : Prop :=
  Fit M H ∧ p ≤ M ∧ t ≤ 512 * (v.cell.cost + v.overhead) ∧
    ∃ a ≤ t, Generate M r z n p H v.cursor v.cell.heap v.cell.ptr t a

theorem word_ok (r : Stream) (n p : ℕ) (hn : n ≤ M)
    (hp : (word r n p H).cursor ≤ M) (f : Fit M (word r n p H).cell.heap) :
    Produced M r none n p H (word r n p H) (wordTime n) := by
  induction n generalizing p H with
  | zero =>
    change Fit M (H.push .nil) at f
    exact ⟨f.back,hp,by simp [wordTime,test,put,word,emit],1,by decide,.halt hp f⟩
  | succ n ih =>
    let U := H.push (.flag (r p))
    let v := word r n (p+1) U
    change Fit M (v.cell.heap.push (.pair H.next v.cell.ptr)) at f
    obtain ⟨e,hq,hk,a,ha,g⟩ := ih (H:=U) (p+1) (by omega) hp f.back
    refine ⟨Fit.back (c:=.flag (r p)) e,by omega,?_,a+1,?_,.bit hn hq e g f⟩
    · change wordTime (n+1) ≤ 512 * ((1 + v.cell.cost + 1) + (1 + v.overhead + 3))
      change wordTime n ≤ 512 * (v.cell.cost + v.overhead) at hk
      simp only [wordTime,step,test,sample,call,put]
      omega
    · simp only [wordTime,step,test,sample,call,put]
      omega

theorem tape_ok (r : Stream) (h n p : ℕ) (hh : h ≤ M) (hn : n ≤ M)
    (hp : (tape r h n p H).cursor ≤ M) (f : Fit M (tape r h n p H).cell.heap) :
    Produced M r (some h) n p H (tape r h n p H) (tapeTime h n) := by
  induction n generalizing p H with
  | zero =>
    change Fit M (H.push .nil) at f
    exact ⟨f.back,hp,by simp [tapeTime,test,put,tape,emit],1,by simp [tapeTime,test,put],.halt hp f⟩
  | succ n ih =>
    let u := word r h p H
    let v := tape r h n u.cursor u.cell.heap
    change Fit M (v.cell.heap.push (.pair u.cell.ptr v.cell.ptr)) at f
    obtain ⟨e,hq,hk,b,hb,j⟩ := ih (H:=u.cell.heap) u.cursor (by omega) hp f.back
    obtain ⟨s,hs,hl,a,ha,i⟩ := word_ok (H:=H) r h p hh hq e
    refine ⟨s,hs,?_,max a b + 1,?_,.row hh hn i j f⟩
    · change tapeTime h (n+1) ≤ 512 *
        ((u.cell.cost + v.cell.cost + 1) + (u.overhead + v.overhead + 3))
      change tapeTime h n ≤ 512 * (v.cell.cost + v.overhead) at hk
      change wordTime h ≤ 512 * (u.cell.cost + u.overhead) at hl
      simp only [tapeTime,step,test,call,put]
      omega
    · simp only [tapeTime,step,test,call,put]
      omega

/-- Read the header pair and its two number cells (four fields and one
test/branch each), reset the store and cursor, emit the height, perform
two calls, and link the input, tape and height. -/
def entrance := 3*(4+2) + 2 + put + 2*call + 2*put

def Fill (M : ℕ) (o : Out) (x : Data) (r : Stream) (z : Generated) (k : ℕ) : Prop :=
  let h := valN o.heap (first o.heap o.ptr)
  let n := valN o.heap (second o.heap o.ptr)
  let A := Heap.empty.push (.nat h)
  Fit M o.heap ∧ At o.heap o.ptr (.pair (.nat h) (.nat n)) ∧ Fit M A ∧
  (feed x []).length ≤ k ∧ z.cursor ≤ k ∧
  ∃ I i t a J j u b,
    Transfer M x A I i t a ∧
    Generate M r (some h) n 0 I z.cursor J j u b ∧
    Fit M (J.push (.pair i j)) ∧
    z.cell.heap = (J.push (.pair i j)).push (.pair 0 J.next) ∧
    z.cell.ptr = J.next + 1 ∧ Fit M z.cell.heap ∧
    k = entrance + t + u ∧ 4*(max a b + 1) ≤ k ∧ z.cursor = h*n

theorem tape_lower (h n : ℕ) : h*n ≤ tapeTime h n := by
  have hh : h ≤ wordTime h := by
    induction h <;> simp only [wordTime, step, test, sample, call, put] <;> omega
  induction n <;> simp only [tapeTime, Nat.mul_zero, Nat.mul_succ, step, test, call, put] <;> omega

theorem start_ok (o : Out) (x : X) (r : Stream) (h n : ℕ)
    (fh : Fit M o.heap) (atH : At o.heap o.ptr (.pair (.nat h) (.nat n)))
    (hp : (startBits h n x r).cursor ≤ M) (f : Fit M (startBits h n x r).cell.heap) :
    Fill M o (pack x) r (startBits h n x r) (entrance + loadTime (pack x) + tapeTime h n) ∧
    entrance + loadTime (pack x) + tapeTime h n ≤
      512 * ((startBits h n x r).cell.cost + (startBits h n x r).overhead) := by
  let A := Heap.empty.push (.nat h)
  let v := load A (pack x)
  let z := tape r h n 0 v.heap
  have endFit : Fit M ((z.cell.heap.push (.pair v.ptr z.cell.ptr)).push
      (.pair 0 z.cell.heap.next)) := f
  have ab : h ≤ M ∧ n ≤ M := Has.small ⟨o.ptr,atH⟩ fh.sound
  obtain ⟨e,_,ht,b,hb,g⟩ := tape_ok (H:=v.heap) r h n 0 ab.1 ab.2 hp endFit.back.back
  obtain ⟨j,a,ha,t⟩ := transfer_ok (H:=A) (pack x) e
  have hl := load_lower (pack x)
  constructor
  · unfold Fill
    simp only [val_nat (first_at atH),val_nat (second_at atH)]
    have hc : (startBits h n x r).cursor = h*n := by
      change z.cursor = h*n
      exact g.cursor.1.trans (Nat.zero_add _)
    refine ⟨fh,atH,j,?_,?_,v.heap,v.ptr,loadTime (pack x),a,z.cell.heap,z.cell.ptr,
      tapeTime h n,b,t,g,endFit.back,rfl,rfl,f,rfl,?_,hc⟩
    · simp only [feed_length,List.length_nil]
      omega
    · exact hc.le.trans ((tape_lower h n).trans (Nat.le_add_left _ _))
    · have sg := g.stack
      have sm : 4*(pack x).cells ≤ loadTime (pack x) :=
        (Nat.mul_le_mul_right _ (by decide : 4 ≤ stage)).trans (Nat.le_add_right _ _)
      unfold entrance call put
      omega
  · have hx : loadTime (pack x) ≤ 512 * v.cost := load_upper _ _
    change tapeTime h n ≤ 512 * (z.cell.cost + z.overhead) at ht
    change _ ≤ 512 * ((1 + (v.cost + z.cell.cost + 1) + 1) + z.overhead)
    unfold entrance call put
    omega

/-! The answer port is a tail loop. Each nonempty row is written before
the transition to its tail. There is no traversal of the output prefix. -/
open RealT4.Print

/-- Fetch a row, compare its tag, branch and select the fields. -/
def fetch := 4 + 2 + 2

/-- One list cell, backward check, five answer cells, three writes,
one advance and one jump. The two projections of each pair share a read. -/
def send := fetch + 2 + 5*fetch + 3 + 1 + 1

def printTime (o : Out) := send * (answers o).data.length + fetch

/-- Pointer and field bounds for exactly the five reads below an
answer pointer. The list pointer is checked in the enclosing loop. -/
def Fields (M : ℕ) (H : Heap) (p : ℕ) :=
  p < H.next ∧ first H p < H.next ∧ second H p < H.next ∧
  first H (second H p) < H.next ∧ second H (second H p) < H.next ∧
  valN H (first H (second H p)) ≤ M ∧ valN H (second H (second H p)) ≤ M

private theorem pair_fields {p : ℕ} (s : Sound M H) (hp : p < H.next) :
    first H p < H.next ∧ second H p < H.next := by
  have h := s _ hp
  cases e : H.mem p <;> rw [e] at h <;>
    simp only [first,second,e,Cell.legal] at * <;> omega

private theorem nat_field {p : ℕ} (s : Sound M H) (hp : p < H.next) :
    valN H p ≤ M := by
  have h := s _ hp
  cases e : H.mem p <;> rw [e] at h <;>
    simp only [valN,e,Cell.legal] at * <;> omega

theorem fields_ok {p : ℕ} (s : Sound M H) (hp : p < H.next) : Fields M H p := by
  obtain ⟨a,b⟩ := pair_fields s hp
  obtain ⟨i,j⟩ := pair_fields s b
  exact ⟨hp,a,b,i,j,nat_field s i,nat_field s j⟩

inductive Writes (M : ℕ) (H : Heap) : ℕ → List Answer → ℕ → Prop
  | stop {p} : p < H.next → (∀ a q, H.mem p ≠ .pair a q) →
      Writes M H p [] fetch
  | more {p a q xs k} : p < H.next → H.mem p = .pair a q → q < p →
      Fields M H a → Writes M H q xs k →
      Writes M H p (readAnswer H a :: xs) (send + k)

def PrintOut (M : ℕ) (o : Out) (xs : List Answer) (k : ℕ) :=
  Fit M o.heap ∧ xs.length ≤ k ∧ Writes M o.heap o.ptr xs k

theorem print_lower (o : Out) : (answers o).data.length ≤ printTime o := by
  unfold printTime send fetch
  omega

theorem writes_ok (s : Sound M H) (p : ℕ) (hp : p < H.next) :
    Writes M H p (readList H p).data (send * (readList H p).data.length + fetch) ∧
    send * (readList H p).data.length + fetch ≤ 512 * (readList H p).cost := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [readList]
    cases e : H.mem p with
    | pair a q =>
      have f := s _ hp
      rw [e] at f
      have hq : q < p := f.2
      obtain ⟨r,b⟩ := ih q hq (hq.trans hp)
      simp only [dite_eq_left hq,List.length_cons,Nat.mul_succ]
      constructor
      · rw [show send * (readList H q).data.length + send + fetch =
            send + (send * (readList H q).data.length + fetch) by omega]
        exact .more hp e hq (fields_ok s (f.1.trans hp)) r
      · unfold send fetch at *
        omega
    | _ =>
      simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
      exact ⟨.stop hp (by simp [e]),by decide⟩

theorem print_ok (o : Out) (s : Sound M o.heap) (h : o.heap.next ≤ M)
    (hp : o.ptr < o.heap.next) :
    PrintOut M o (answers o).data (printTime o) ∧ printTime o ≤ 512*(answers o).cost := by
  obtain ⟨p,k⟩ := writes_ok s _ hp
  exact ⟨⟨⟨s,h⟩,print_lower o,p⟩,k⟩

open RealT4.Schedule

def fillTime (n : ℕ) (x : X) :=
  entrance + loadTime (pack x) + tapeTime (heightOut n) (countOut n)

theorem fill_lower (n : ℕ) (x : X) (r : Stream) : (fill n x r).cursor ≤ fillTime n x := by
  rw [fill_eq]
  exact (tape_lower (heightOut n) (countOut n)).trans (Nat.le_add_left _ _)

theorem fill_ok {n w : ℕ} (x : X) (r : Stream) (hs : headerSafe n w)
    (hd : Flip.draws n ≤ wordCap n w) (s : Sound (wordCap n w) (fill n x r).cell.heap)
    (h : (fill n x r).cell.heap.next ≤ wordCap n w) :
    Fill (wordCap n w) (header n) (pack x) r (fill n x r) (fillTime n x) ∧
    fillTime n x ≤ 512 * ((fill n x r).cell.cost + (fill n x r).overhead) := by
  have hc : (fill n x r).cursor = Flip.draws n := by rw [fill_eq]
  have atH : At (header n).heap (header n).ptr
      (.pair (.nat (heightOut n)) (.nat (countOut n))) := by
    rw [hs.2.2.2.1,hs.2.2.2.2]
    exact hs.1
  exact start_ok (header n) x r (heightOut n) (countOut n)
    ⟨hs.2.1,hs.2.2.1⟩ atH (hc.le.trans hd) ⟨s,h⟩

/-- The word bound is only an invariant. Changing it cannot select a
different input suffix, stored row, bit cursor or answer stream. -/
theorem Read.unique {l H r J p k a} (s : Read M l H r J p k a) :
    ∀ {N m K q t b}, Read N l H m K q t b →
      r=m ∧ J=K ∧ p=q ∧ k=t ∧ a=b := by
  induction s <;> intro N m K q t b h <;> cases h <;> grind [Atom]

theorem Generate.unique {r z n p H v J j k a} (s : Generate M r z n p H v J j k a) :
    ∀ {N u K q t b}, Generate N r z n p H u K q t b →
      v=u ∧ J=K ∧ j=q ∧ k=t ∧ a=b := by
  induction s <;> intro N u K q t b h <;> cases h <;> grind

theorem Writes.unique {p xs k} (s : Writes M H p xs k) :
    ∀ {N ys t}, Writes N H p ys t → xs=ys ∧ k=t := by
  induction s <;> intro N ys t h <;> cases h <;> grind

end RealT4.Ports
