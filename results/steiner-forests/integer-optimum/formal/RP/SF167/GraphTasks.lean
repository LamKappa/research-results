import RP.SF167.MappedWalk
import RP.SF167.Spine
import RP.SF167.TariffRead
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}
variable {L K : Finset (V × V)} {q : V × V → ℚ} {c : ℚ} {n : ℕ}


/-- A purely logical graph of paid endpoint tasks. Its zero weights
are used for no cost or procurement comparison. -/
def jobGraph : Net V (V × V) D :=
  letI := g.data.codeV
  ⟨g.data.reset inferInstance,id,g.ask,fun _ => 0,fun _ => le_rfl⟩

def licensed (K : Finset (V × V)) (A₀ : Finset D) :=
  g.jobGraph.onNames A₀ K

omit [Fintype V] [DecidableEq E] in
theorem license (h : ∀ l, g.jobGraph.closed K l →
      ∀ d ∈ A₀, l (g.ask d).1=l (g.ask d).2) : g.licensed K A₀ := by
  intro d hd
  exact g.jobGraph.walk_iff_cut.mpr fun l hl => h l hl d hd

omit [Fintype V] in
theorem supply_forces (hf : g.licensed K A₀) (hs : Parcel.Supplied g F K) : g.onNames A₀ F := by
  intro d hd
  apply g.walk_iff_cut.mpr
  intro l hl
  exact g.jobGraph.walk_const (hf d hd) (fun e he => g.walk_const (hs _ he) hl)

omit [Fintype V] in
theorem links_agree (hf : g.forest Q)
    (hs : ∀ W ∈ g.labelsOf Q B, ∃ x y, g.walk Q x y ∧ g.strand Q B W = g.path Q x y ∧
      l x=l y) : g.agrees Q B l := by
  intro x hx y hy hw
  apply sub_eq_zero.mp
  have heq : (∑ W ∈ g.labelsOf Q B, ∑ i ∈ g.strand Q B W,
        if ¬g.walk (Q.erase i) x y then g.jump l i else 0) =
      ∑ i ∈ Q, if ¬g.walk (Q.erase i) x y then g.jump l i else 0 :=
    sum_fiberwise_of_maps_to (g:=g.usersOf Q B) (fun _ h => mem_image_of_mem _ h)
      (fun i => if ¬g.walk (Q.erase i) x y then g.jump l i else 0)
  rw [g.path_formula hf hw,path,sum_filter,← heq]
  apply sum_eq_zero
  intro W hW
  obtain ⟨u,v,hv,he,h1⟩ := hs _ hW
  have hite (e) (he' : e ∈ g.strand Q B W) : ¬ g.walk (Q.erase e) x y ↔ (x,y) ∈ W := by
    rw [← (mem_filter.mp he').2,g.users_mem hx hy hw,in_path,
      and_iff_right ((mem_filter.mp he').1)]
  by_cases hn : (x,y) ∈ W
  · rw [sum_congr rfl (g:=g.jump l) (fun e he' => ite_eq_left ((hite e he').mpr hn)),he,
      ← g.path_formula hf hv l,h1,sub_self]
  exact sum_eq_zero (fun e he' => ite_eq_right (mt (hite e he').mp hn))

def estimate [Fintype E] (q : V × V → ℚ) (K : Finset (V × V)) (n : ℕ) (c : ℚ) :=
  Parcel.Supplied g univ K ∧ K.card ≤ n ∧ ∑ e ∈ K, q e ≤ c

variable [Fintype E]
def Job (q : V × V → ℚ) (A₀ : Finset D) (n : ℕ) (c : ℚ) :=
  ∃ K, g.estimate q K n c ∧ g.licensed K A₀

def GroupJob (q : V × V → ℚ) (Q : Finset E) (B : Finset V) (n : ℕ) (c : ℚ) :=
  ∃ K, g.estimate q K n c ∧ ∀ l, g.jobGraph.closed K l → g.agrees Q B l


end
end R67.Net
