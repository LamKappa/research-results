import RealT4.Expectation

/-!
A finite Las Vegas experiment. The public controller computes H and R, then
requests R·H independent fair bits. All its tapes, including those that trigger
the deterministic tail, have an actual final answer. The expectation is stated
without real logarithms or fractions by clearing the uniform denominator and
squaring. No probability distribution on the input is assumed.
-/
noncomputable section
namespace RealT4.Schedule
open RealT4.Machine RealT4.Circuit RealT4.Scale RealT4.Probability

variable {X Y : Type} [Fmt X] [Fmt Y]

def Finished (n w : ℕ) (o : Phys.Out) (y : Y) : Prop :=
  At o.heap o.ptr (pack y) ∧ Sound (wordCap n w) o.heap ∧ o.heap.next ≤ wordCap n w

def headerSafe (n w : ℕ) : Prop :=
  At (header n).heap (header n).ptr (.pair (.nat (H n)) (.nat (R n))) ∧
  Sound (wordCap n w) (header n).heap ∧ (header n).heap.next ≤ wordCap n w ∧
  heightOut n=H n ∧ countOut n=R n

def TapeSpace (n : ℕ) : Prop :=
  (plans n).Nodup ∧ (plans n).length = 2^nBits n ∧ 0 < (plans n).length ∧
    ∀ s, s ∈ plans n ↔ s.length=R n ∧ ∀ b ∈ s, b.length=H n

theorem tape_space (n : ℕ) : TapeSpace n := by
  rw [TapeSpace,plans_eq]
  exact ⟨paths_unique n,paths_size n,(Nat.pow_pos (by decide : 0 < 2)).trans_eq
    (paths_size n).symm,fun _ => all_paths⟩

theorem header_safe {n w : ℕ} (hw : 8*12 ≤ w) : headerSafe n w := by
  have cap := (header_fit n).trans (cap_mono _ hw)
  have h := header_ok n
  have e := (header_cost n).2
  exact ⟨h.resultAt,widen_heap h.sound cap,e.trans ((show 101+60*n ≤ limit n by
    unfold limit;omega).trans cap),height_eq n,count_eq n⟩

/-- p is a fixed finite description. Bits have one fixed interpretation,
unrelated to the input, before the computation starts. -/
def VegasAt (p : Code (ℕ × X × Random.Tape) Y) (ok : X → Y → Prop)
    (n : ℕ) (x : X) (w b : ℕ) : Prop :=
  headerSafe n w ∧ TapeSpace n ∧
  (∀ s ∈ plans n, nBits n ≤ time p n x s ∧ time p n x s ≤ wordCap n w ∧
     ∃ y, ok x y ∧ Finished n w (physical p n x s) y) ∧
  (total (plans n) (time p n x))^2 ≤
    (plans n).length^2 * (n+1)^3 * slack n ^ b

def widthFor (m k : ℕ) := 8*(m+20+k)
def squareFor (e k : ℕ) := 18+10*(e+3+(16+k+1))

theorem vegas {p : Code (ℕ × X × Random.Tape) Y} {ok : X → Y → Prop}
    {n k m e : ℕ} {x : X} {v : Random.Tape → ℕ} {out : Random.Tape → Y}
    (hc : cells x ≤ 5+6*n) (hx : InputOK (words (H n) 1) x)
    (floor : ∀ s ∈ choices n, n ≤ v s)
    (short : ∀ s ∈ choices n, v s ≤ words (H n) m)
    (price : total (choices n) v ≤ (choices n).length *
      (2*(rateR (Scale.scale n)+1)*slow (H n) e))
    (works : ∀ s ∈ choices n,
      Runs (words (H n) k) p (H n,x,s) (out s) (bill (H n) (v s) k))
    (output : ∀ s ∈ choices n, ok x (out s)) :
    VegasAt p ok n x (widthFor m k) (squareFor e k) := by
  have hb : ∀ s ∈ choices n, time p n x s ≤ bill (H n) (v s) (16+k+1) :=
    fun s hs => (body hc hx hs (floor s hs) (works s hs)).2.2.2
  have he := average _ _ _ _ _ _ _ (size_pos _ |>.trans_le (size_r _)) hb price
  refine ⟨header_safe (by unfold widthFor;omega),tape_space n,?_,?_⟩
  · intro s hs
    rw [plans_eq] at hs
    have hprice := (cost_address (k:=16+k+1) (short s hs)).trans
      (cap_mono n (show 8*(m+1+(16+k+1)) ≤ widthFor m k by unfold widthFor;omega))
    obtain ⟨ha,hm,hp,ht⟩ := body hc hx hs (floor s hs) (works s hs)
    have hword := (words_bound n (k+1)).trans
      (cap_mono n (show 8*(k+1) ≤ widthFor m k by unfold widthFor;omega))
    exact ⟨(bits_paid _).trans (Nat.le_add_right _ _),ht.trans hprice,
      out s,output s hs,ha,widen_heap hm hword,hp.trans hprice⟩
  · rw [plans_eq]
    exact average_square he

end RealT4.Schedule

namespace RealT4.Random
open RealT4.Machine RealT4.Circuit RealT4.Scale RealT4.Schedule

/-- Three-list randomized algorithm. b and w are absolute constants. -/
theorem three_las_vegas :
    ∃ w b : ℕ, ∀ n (x : Triple), Within n x → VegasAt Random.program Correct n x w b := by
  refine ⟨widthFor 6 exponent,squareFor 0 exponent,?_⟩
  intro n x hx
  have he := expected_budget (Board.Fits.up (size_fit _).le (Board.tagged_fits hx))
  have price : total (choices n) (budget (Scale.scale n) (Board.tagged x)) ≤
      (choices n).length*(2*(rateR (Scale.scale n)+1)*slow (H n) 0) := by
    rw [slow_zero,mul_one];exact he
  exact vegas (out:=replies (Scale.scale n) x) (triple_cells hx) (triple_small _ _)
    (fun s _ => ((size_fit _).le.trans (size_r _)).trans (floor _ _ s))
    (fun _ _ => short _ _ _) price (fun _ hs => run_three hx hs)
    (fun _ _ => replies_correct hx _)

end RealT4.Random
