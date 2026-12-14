import RealT4.Scale

noncomputable section
namespace RealT4.Board
open RealT4.Ordered

/-- A public polynomial word range on original positions. Values are unrestricted. -/
def fits (n : ℕ) (l : Block) := l.length ≤ n ∧ ∀ t ∈ l, t.2 < n
def Fits (n : ℕ) (x : Instance) := fits n (A x) ∧ fits n (B x) ∧ fits n (C x)
def empty (x : Instance) := (A x).isEmpty || (B x).isEmpty
def zeroSum (xs : Block) : ℝ := xs.foldr (fun t z => |t.1|+z) 0
def unitScale (x : Instance) : ℝ := zeroSum (A x)+zeroSum (B x)

def marks (x : Instance) : List Report :=
  (C x).map (fun c =>
    (c.2,decide (c.1=0), ((A x).headD zeroItem).2,((B x).headD zeroItem).2))

variable {x : Instance} {n : ℕ}

theorem fits_up {n m : ℕ} (he : n ≤ m) {l} (hx : fits n l) : fits m l :=
  ⟨hx.1.trans he, fun t h => (hx.2 t h).trans_le he⟩
theorem Fits.up {n m : ℕ} (he : n ≤ m) {x} (hx : Fits n x) : Fits m x :=
  ⟨fits_up he hx.1,fits_up he hx.2.1,fits_up he hx.2.2⟩
theorem Fits.values (hx : Fits n x) (r : Bool) : fits n (Board.values x r) := by
  cases r; exact hx.1;exact hx.2.1

theorem empty_reports (h : empty x=true) : Reports x [] := by
  constructor
  · simp
  · intro c _ hc
    obtain ⟨_,a,ha,b,hb,_⟩ := hc
    simp [empty] at h
    rcases h with h|h
    · simp [h] at ha
    · simp [h] at hb

theorem nonempty (h : empty x=false) (r : Bool) : 0 < (values x r).length := by
  have he : A x ≠ [] ∧ B x ≠ [] := by simpa [empty] using h
  cases r
  · exact List.length_pos_iff.mpr he.1
  · exact List.length_pos_iff.mpr he.2

theorem zero_nonneg (xs : Block) : 0 ≤ zeroSum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih => exact add_nonneg (abs_nonneg _) ih

theorem zero_mem (xs : Block) (h : zeroSum xs ≤ 0) : ∀ a ∈ xs, a.1 = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change |a.1|+zeroSum xs ≤ 0 at h
    have ha := abs_nonneg a.1
    have hs := zero_nonneg xs
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact abs_eq_zero.mp (by linarith)
    · exact ih (by linarith) p hp

theorem first_mem (xs : Block) (h : 0 < xs.length) : xs.headD zeroItem ∈ xs := by
  cases xs <;>simp_all

theorem flat_reports (he : empty x=false) (hs : ¬0 < unitScale x) : Reports x (marks x) := by
  unfold unitScale at hs
  have ha := zero_nonneg (A x)
  have hb := zero_nonneg (B x)
  have va := zero_mem (A x) (by linarith)
  have vb := zero_mem (B x) (by linarith)
  constructor
  · intro r hr ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    have h₀ : c.1=0 := of_decide_eq_true ht
    have ma := first_mem (A x) (nonempty he false)
    have mb := first_mem (B x) (nonempty he true)
    exact ⟨c,hc,rfl,_,ma,_,mb,rfl,rfl,by rw [va _ ma,vb _ mb,h₀,zero_add]⟩
  · intro c hc hp
    obtain ⟨_,a,hai,b,hbi,_,_,heq⟩ := hp
    rw [va _ hai,vb _ hbi,zero_add] at heq
    refine ⟨_,List.mem_map_of_mem hc,rfl,decide_eq_true heq.symm⟩

end RealT4.Board
