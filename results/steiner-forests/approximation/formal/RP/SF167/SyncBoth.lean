import RP.SF167.SyncRandom

namespace Tempo.Joint
open QCode
theorem inside {w : Word} {q : ℚ} (h : q ∈ w) :
    breadth q ≤ Scale.limbs.size w := by
  induction w with
  | nil => contradiction
  | cons a l ih =>
    rw [Scale.more]
    rcases List.mem_cons.mp h with rfl|h
    · simp only [breadth,Scale.volume];omega
    exact (ih h).trans (Nat.le_add_left ..)

def DigitBound (q : ℚ) (k : ℕ) := q.num.natAbs≤2^k ∧ q.den≤2^k

theorem bounded_record {t : Record} {z : Word × Word} {q : ℚ}
    (h : z ∈ t) (hq : q ∈ z.1 ++ z.2) {b : ℕ} (he : bill .limbs t≤b) :
    DigitBound q b := by
  have ht := (Scale.limbs.rent z.1 z.2).trans ((entry_charge h).trans he)
  have hu := inside hq
  rw [Scale.append] at hu
  have hh := Nat.pow_le_pow_right (n:=2) (by decide) (show breadth q≤b by omega)
  exact ⟨(limit_num q).trans hh,(limit_den q).trans hh⟩

/-- A common, tariff-independent arithmetic trace. Every read of a
header is a delimiter, no floor is queried, and the two bounds apply
to the same finite program and to the same intermediate rationals. -/
structure Executes (p : Program) (k d : ℕ) (x y : Word) (n b : ℕ) : Prop where
  same : ∀ m,(p.run m x).1=y
  cells : (p.run .cells x).2 ≤ (n+2)^k
  limbs : (p.run .limbs x).2 ≤ (b+2)^d
  history : ∃ t,Trace p x y t ∧ t.length≤(n+2)^k ∧
    bill .cells t≤(n+2)^k ∧ bill .limbs t≤(b+2)^d ∧
    ∀ z ∈ t,∀ q ∈ z.1++z.2,DigitBound q ((b+2)^d)

def Strong {I : Type} (s b : I → ℕ) (x y : I → Word) :=
  ∃ p : Program,∃ k d : ℕ, (∀ m, Tempo.Runs m p x y) ∧
    ∀ i,Executes p k d (x i) (y i) (s i) (b i)

theorem same_program {I : Type} {s b : I → ℕ} {x y : I → Word}
    (hs : Small s (fun i => Scale.cells.size (x i)))
    (hb : Small b (fun i => Scale.limbs.size (x i)))
    (h : Fast (I:=I × Scale) Prod.snd (fun t => x t.1) (fun t => y t.1)) :
    Strong s b x y := by
  obtain ⟨p,⟨h₁,h₂⟩,he⟩ := h
  obtain ⟨k,hk⟩ := hs.trans (h₂.pull (fun i => (i,Scale.cells)))
  obtain ⟨d,hd⟩ := hb.trans (h₂.pull (fun i => (i,Scale.limbs)))
  refine ⟨p,k,d,fun r => ⟨fun i => h₁ (i,r),h₂.pull (fun i => (i,r))⟩,
    fun i => ⟨fun m => h₁ (i,m),hk i,hd i,?_⟩⟩
  obtain ⟨t,ht⟩ := he (i,Scale.cells)
  have hn := (ht.accounts .cells).1.2.trans (hk i)
  have hv := (ht.accounts .limbs).1.2.trans (hd i)
  exact ⟨t,ht,(length_bound .cells t).trans hn,hn,hv,
    fun _ hz _ hq => bounded_record hz hq hv⟩
end Tempo.Joint
