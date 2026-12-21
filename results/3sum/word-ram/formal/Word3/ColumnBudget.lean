import Word3.Columns
import Word3.LogCount

/-! Fully charged repeated readout. The data and answer blocks occupy
    U times a polylogarithmic number of words. The same U controls the
    time, including the initial power loop, transposition, target digits,
    representative lookup, relocation and final writes. -/
namespace Word3.Columns
open Word3.Ram Word3.Zero.Low

def rate (n κ h b c D K : ℕ) :=
  setupTime κ h + 4 + (cellTime D K (terminalTime n b c K) + 4)

def afterReps (D K N : ℕ) := endAt D K + N
def afterData (D K N U : ℕ) := afterReps D K N + Packet.requestCount D K * U
def layout (D K N U : ℕ) := afterData D K N U + 2*U
def areaRate (D K : ℕ) := endAt D K + 1 + Packet.requestCount D K + 2

theorem layout_room {D K N U s w : ℕ} (h : layout D K N U ≤ s) (hw : s ≤ w) :
    Room s w D K U (afterReps D K N) (afterData D K N U) ∧
    RepRoom s D K N (endAt D K) (afterData D K N U) U := by
  unfold layout afterData afterReps at *
  exact ⟨⟨by omega,by omega,by omega,h,.inl le_rfl,hw⟩,
    ⟨le_rfl,by omega,.inl (by omega)⟩⟩

theorem layout_bound {D K N U : ℕ} (h : N ≤ U) :
    layout D K N U ≤ areaRate D K * (U+1) := by
  unfold layout afterData afterReps areaRate
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem budget_bound (n κ h b c D K U : ℕ) :
    budget κ h D K U (terminalTime n b c K) ≤ rate n κ h b c D K * (U+1) := by
  unfold budget rate
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

variable {A : Type} {N D H : A → ℕ}

theorem bits_tiny (N : A → ℕ) : Tiny N (fun x => (N x+2).log2+1) :=
  ⟨1,fun x => by rw [Nat.pow_one]; exact Nat.le_succ _⟩

theorem group_tiny (hd : Tiny N D) (js : List ℕ) : Tiny N (fun x => groupTime (D x) js) := by
  induction js with
  | nil => exact Tiny.const _ 1
  | cons j js ih =>
    exact (((Tiny.const N (58+17*j)).add ((Tiny.const N 141).mul
      (((Tiny.const N 6).mul hd).pow j))).add ih).add (Tiny.const N 1)

theorem rate_tiny (hd : Tiny N D) (hh : Tiny N H) (κ b c K : ℕ) :
    Tiny N (fun x => rate (N x) κ (H x) b c (D x) K) := by
  have a := ((Tiny.const N 419).add ((Tiny.const N 39).mul hh)).add (Tiny.const N (17*κ))
  have z := (Tiny.const N 89).add (group_tiny hd (Emit.degrees K))
  have q := (Tiny.const N 124).add ((Tiny.const N 192).mul hd)
  have t := (Tiny.const N (Emit.timeFactor 0 c (2*b-1) K)).mul ((bits_tiny N).pow (2*K))
  have u := (((Tiny.const N 227).add z).add q).add ((Tiny.const N 32).mul t)
  exact (a.add (Tiny.const N 4)).add (u.add (Tiny.const N 4))

theorem requests_tiny (hd : Tiny N D) (K : ℕ) :
    Tiny N (fun x => Packet.requestCount (D x) K) :=
  ((Tiny.const N (4*K+3)).mul
    ((((Tiny.const N 6).mul hd).add (Tiny.const N 1)).pow (2*K))).of_le
      (fun _ => Zero.triple_queries_bound _ K)

theorem end_tiny (hd : Tiny N D) (K : ℕ) : Tiny N (fun x => endAt (D x) K) := by
  have req := requests_tiny hd K
  have words := (Tiny.const N (4*K+3)).add ((Tiny.const N 2).mul req)
  have space := (Tiny.const N (Packet.window (Emit.head 0 K) K)).add words
  exact (Tiny.const N base).add ((space.add (Tiny.const N 2)).add hd)

theorem area_tiny (hd : Tiny N D) (K : ℕ) : Tiny N (fun x => areaRate (D x) K) :=
  (((end_tiny hd K).add (Tiny.const N 1)).add (requests_tiny hd K)).add (Tiny.const N 2)

end Word3.Columns
