import RealT4.Prescribed
import RealT4.PhysicalRun

noncomputable section
namespace RealT4.AP
open RealT4.Machine

variable {u K : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

/-- The concrete output pointer and charges are obtained by executing the fixed
program on an initially empty store. The mathematical product does not appear
in the implementation of Phys.start. Every write targets the next free cell. -/
theorem physical (s : RawOK u K X Y Q) {δ : ℝ} (hδ : 0 < δ) :
    let o := Phys.start multiply ((u,K,δ),Q,Y,X)
    let B := footprint u X.length Y.length Q.length K
    At o.heap o.ptr (pack (product u K X Y Q)) ∧ Sound (cap u) o.heap ∧
      o.cost ≤ B ∧ o.heap.next ≤ B ∧ B < 2^wordBits u ∧ cap u < 2^wordBits u := by
  have proof := Phys.from_empty (prescribed s hδ).1 (s.legal δ)
  have cost := proof.ticks
  have grew := proof.grow.2.1
  change _ ≤ cells ((u,K,δ),Q,Y,X) + mainBound u X.length Y.length Q.length K at cost
  change _ ≤ 0 + (cells ((u,K,δ),Q,Y,X) + mainBound u X.length Y.length Q.length K) at grew
  rw [raw_cells] at cost
  rw [zero_add,raw_cells] at grew
  exact ⟨proof.resultAt,proof.sound,cost,grew,
    footprint_short s.xl s.yl s.ql s.ku,cap_short u⟩

/-- A polynomial bound on the coordinates and lengths suffices. The header
depends only on the public scale and the fixed degree. -/
def fmtBits (n c : ℕ) := bits n*c

theorem fmt_dominates (n c : ℕ) : n^c ≤ lim (fmtBits n c) := by
  unfold lim fmtBits
  rw [pow_mul]
  exact Nat.pow_le_pow_left (fits_bits n).le c

theorem RawOK.enlarge {v : ℕ} (s : RawOK u K X Y Q) (he : u ≤ v) :
    RawOK v K X Y Q := by
  have ht : lim u ≤ lim v := Nat.pow_le_pow_right (by decide) he
  refine ⟨s.kp,s.ku.trans ht,s.xl.trans ht,s.yl.trans ht,s.ql.trans ht,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,b,c,d⟩ := s.xf _ hx
    exact ⟨a.trans ht,b.trans ht,c,d.trans ht⟩
  · intro y hy
    obtain ⟨a,b,c⟩ := s.yf _ hy
    exact ⟨a.trans ht,b.trans ht,c.trans ht⟩
  · intro q hq
    obtain ⟨a,b⟩ := s.qf _ hq
    exact ⟨a.trans ht,b.trans ht⟩

end RealT4.AP
