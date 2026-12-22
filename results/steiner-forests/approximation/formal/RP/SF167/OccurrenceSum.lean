import RP.SF167.Brief
import RP.SF167.Coupled
namespace R67.Era
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {i j : Mask D} {J K U W : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}


def total (A : Finset (Occ V E)) (f : Occ V E → ℚ) :=
  ∑ b ∈ A, f b*b.1.len
def timesOf (g : Net V E D) (T : Finset (Era V E)) (i : Mask D) :=
  fiber (book g T) (g.word recordOf) i
abbrev letter (g : Net V E D) (b : Occ V E) := word g b.2
abbrev weight (g : Net V E D) (F : Finset E) (b : Occ V E) := g.width F (Net.tag b.2)
abbrev crossings (g : Net V E D) (F : Finset E) (b : Occ V E) :=
  g.crossingSet F (Net.tag b.2)

theorem mem_times : b ∈ timesOf g T i ↔ b ∈ book g T ∧ letter g b=i := mem_filter
namespace total
variable {f j' : Occ V E → ℚ} {A : Finset (Occ V E)}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem eq (h : ∀ b ∈ A,f b=j' b) : total A f=total A j' :=
  sum_congr rfl fun _ hb => congrArg (·*_) (h _ hb)
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem le (h : ∀ b ∈ A,f b≤j' b) : total A f≤total A j' :=
  sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (h _ hb) b.1.pos.le
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem nn (h : ∀ b ∈ A,0≤f b) : 0 ≤ total A f :=
  sum_nonneg fun b hb => mul_nonneg (h _ hb) b.1.pos.le

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem add (A : Finset (Occ V E)) (f f' : Occ V E → ℚ) :
    total A (fun i => f i + f' i) = total A f + total A f' := by
  simp only [total,add_mul,sum_add_distrib]
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem sub (A : Finset (Occ V E)) (f f' : Occ V E → ℚ) :
    total A (fun i => f i - f' i) = total A f - total A f' := by
  simp only [total,sub_mul,sum_sub_distrib]
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem scale (A : Finset (Occ V E)) (c : ℚ) (f : Occ V E → ℚ) :
    total A (fun i => c*f i) = c*total A f := by
  simp only [total,mul_assoc,mul_sum]
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem all {X : Type} (L : Finset X) (A : Finset (Occ V E)) (f : X → Occ V E → ℚ) :
    total A (fun b => ∑ x ∈ L,f x b) = ∑ x ∈ L,total A (f x) := by
  simp only [total,sum_mul]
  rw [sum_comm]
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem unit (A : Finset (Occ V E)) (c : ℚ) :
    total A (fun _ => c)=c*(∑ b ∈ A,b.1.len) := by unfold total;rw [mul_sum]

omit [Fintype D] in
theorem over (f : Occ V E → ℚ) :
    total (book g T) f=sumOver g T (fun r U => f ⟨r,U⟩) :=
  posted g T (fun r U => f ⟨r,U⟩)
theorem within (g : Net V E D) (T : Finset (Era V E)) (i : Mask D) (f : Occ V E → ℚ) :
    total (book g T) (fun b => if letter g b=i then f b else 0)=total (timesOf g T i) f := by
  simp only [total,timesOf,fiber,ite_mul,zero_mul,←sum_filter]
  rfl

variable (hc : ActualClock g P F h Y T)
include hc
theorem amount (i : Mask D) (c : ℚ) :
    total (timesOf g T i) (fun _ => c)=c*g.publicTime P h i := by
  rw [unit,←read_time hc]
  rfl
theorem split (f : Occ V E → ℚ) :
    total (book g T) f=∑ i ∈ g.labels P h,total (timesOf g T i) f :=
  (sum_fiberwise_of_maps_to (g:=g.word recordOf)
    (fun _ h => listed hc h) (fun b => f b*b.1.len)).symm
theorem row (f : Mask D → ℚ) :
    total (book g T) (fun b => f (letter g b)) =
      ∑ i ∈ g.labels P h, f i*g.publicTime P h i := by
  rw [over]
  exact label_bill hc f
theorem sumAll (f : Mask D → Occ V E → ℚ) :
    (∑ i ∈ g.labels P h,total (timesOf g T i) (f i)) =
      total (book g T) (fun b => f (letter g b) b) := by
  rw [split hc]
  apply sum_congr rfl
  intro i _
  exact eq fun b hb => by rw [(mem_times.mp hb).2]

end total
end
end R67.Era
