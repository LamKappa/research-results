import RP.SF167.ChainTable
import RP.SF167.Estimates
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band

variable {W₁ W₂ W₃ : Finset (V × V)} {z₀ : V × V} {h₀ : Ruler g q}


def projected (q : V → V → ℚ) (z : V × V) := q z.1 z.2
def expense (q : V → V → ℚ) (W : Finset (V × V)) := ∑ e ∈ W,projected q e

def Ruler.net (h₀ : Ruler g q) : Net V (V × V) D :=
  { g.jobGraph with cost := projected q, nn := fun z => h₀.nn z.1 z.2 }

theorem Ruler.step (h₀ : Ruler g q) (hs : Supplied g univ W₁)
    (he : h₀.net.StepEdge W₁ z₀ x y) :
    g.walk univ x y ∧ h₀.net.cost z₀=q x y := by
  rcases he with ⟨h,h'|h'⟩
  · change z₀=(x,y) at h';subst z₀;exact ⟨hs _ h,rfl⟩
  · change z₀=(y,x) at h';subst z₀;exact ⟨g.walk_symm (hs _ h),h₀.swap (hs _ h)⟩

theorem Ruler.code (hq : Ruler g q) (hs : Supplied g univ W₁)
    (he : hq.net.RootCode W₁ x Y c) (hy : y ∈ Y) :
    g.walk univ x y ∧ q x y ≤ c := by
  induction he with
  | spot h =>
    rw [mem_singleton.mp (h hy)]
    exact ⟨g.walk_self ..,(hq.free _).le⟩
  | lift he _ ih =>
    obtain ⟨h1,h2⟩ := hq.step hs he
    obtain ⟨h3,h4⟩ := ih hy
    rw [h2]
    exact ⟨g.walk_trans h1 h3,(hq.triangle h1 h3).trans (add_le_add le_rfl h4)⟩
  | fork h1 h2 _ ih ik =>
    rcases mem_union.mp hy with h|h
    · exact ⟨(ih h).1,(ih h).2.trans (le_add_of_nonneg_right h2.real.price)⟩
    exact ⟨(ik h).1,(ik h).2.trans (le_add_of_nonneg_left h1.real.price)⟩

theorem Ruler.funded (hq : Ruler g q) (hs : Supplied g univ W₁)
    (hw : g.jobGraph.walk W₁ x y) :
    g.walk univ x y ∧ q x y ≤ expense q W₁ := by
  obtain ⟨_,he,h⟩ := Net.to_root (g:=hq.net) (S:={y}) (x:=x)
    (Subset.refl W₁) fun _ h => (mem_singleton.mp h).symm ▸ hw
  obtain ⟨hx,hc⟩ := hq.code hs h (mem_singleton_self _)
  exact ⟨hx,hc.trans he⟩

theorem Ruler.spend_one (_hq : Ruler g q) (hw : g.walk univ x y)
    (ha : ∀ x y,g.walk univ x y → q' x y ≤ q x y) : Wire g univ q' x {y} 1 (q x y) :=
  (Wire.single hw).relax (Subset.refl _) le_rfl (ha _ _ hw)

end
end R67.Parcel
