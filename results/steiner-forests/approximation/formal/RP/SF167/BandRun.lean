import RP.SF167.HighFromGraph
import RP.SF167.BandGuarantee
/-! Interface between the constructive finite price history and the
nonnegative unrooted separation proof. No claim of executing the underlying
choices on a binary machine is made by these propositions. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {j : V → ℕ} {D₀ k m n : ℕ}


variable [Fintype V]

def Verified (g : Net V E D) (N : Finset E) (k : ℕ) (sc : g.Scanner N) :=
  ∀ p, (∀ v, 0 ≤ p v) → sc.run p = none → Covered g N p k

theorem verified_exists (g : Net V E D) (N : Finset E) (h0 : Enough shifts k) :
    ∃ sc : g.Scanner N, Verified g N k sc := by
  have one (p : V → ℚ) :
      ∃ a, (∀ v, 0 ≤ p v) → g.Separation N p a ∧ (a = none → Covered g N p k) := by
    by_cases hp : ∀ v, 0 ≤ p v
    · rcases band_separation g N hp h0 with ⟨F,S,h⟩|⟨hc,hs⟩
      · exact ⟨some (F,S),fun _ => ⟨h,by simp⟩⟩
      · exact ⟨none,fun _ => ⟨hs,fun _ => hc⟩⟩
    · exact ⟨none,fun h => (hp h).elim⟩
  choose run hr using one
  exact ⟨⟨run,fun p hp => (hr p hp).1⟩,fun p hp => (hr p hp).2⟩

variable [Fintype E] {P : Finset E} {h : History E}
def Recorded (k : ℕ) (a : g.HighRun P h) :=
  ∀ n, Verified _ _ k (a.scans n)

theorem recorded_exists (h0 : Enough shifts k) (hh : g.Progress P g.cost h) :
    ∃ a : g.HighRun P h, Recorded k a := by
  obtain ⟨X,b,hr⟩ := g.roster_exists hh
  choose scan hscan using fun n => verified_exists (g.scaled hr n) (g.menu P h b) h0
  obtain ⟨hpath⟩ := g.stages_exist hr scan
  exact ⟨⟨X,b,hr,scan,hpath⟩,hscan⟩

theorem all_levels (h0 : Enough shifts k) (hg : g.possible)
    (es : List E) (hall : ∀ e, e ∈ es) (P : Finset E) :
    ∃ a : g.HighRun P (g.ordinary es P),
      Recorded k a ∧ g.completes P a.actual ∧ g.bill a.actual ≤ 2*g.ordinaryY es P ∧
      ∀ F, g.completes P F →
        ∃ K Y, g.Groups P (g.ordinary es P) a.names a.prizes (realIds V (P ∪ F)) K Y ∧
          Y ≤ g.ordinaryY es P ∧
          (a.price (g.ordinary_spec hg es hall P)).admissible (g.bill F) Y ∧
          g.bill a.actual ≤ 2*R67.u*g.ordinaryY es P + haltWeight*g.bill F + R67.k*Y +
           quoteSlack*R67.k*g.ordinaryY es P := by
  have hh := g.ordinary_spec hg es hall P
  obtain ⟨a,h⟩ := recorded_exists h0 hh
  exact ⟨a,h,(a.feasible hh).1,(a.feasible hh).2,fun _ h => a.analysis hh h⟩

end Band
end
end R67.Net
