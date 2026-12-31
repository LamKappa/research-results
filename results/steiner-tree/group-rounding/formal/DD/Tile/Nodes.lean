import DD.Tile.FastCuts
namespace DD.Tile
def aperture : ℕ → ℚ
  | 0 => 0
  | 1 => 1/4
  | 2 => 3/8
  | 3 => 1/2
  | 4 => 29/50
  | 5 => 16/25
  | 6 => 7/10
  | _ => 0

def low (j : ℕ) := if j < 6 then aperture j else 0
def roof (j : ℕ) := if j < 6 then aperture (j+1) else 0
def stopLine (i : ℕ) : Line := ⟨6,0,-(i:ℚ)⟩
def turnLine (a b : ℚ) : Line := ⟨3*a,3*b,-a-b⟩
def turns : List Line :=
  [turnLine 0 1, turnLine (-1) 1, turnLine 5 4, turnLine 1 2,
    turnLine 5 1, turnLine 2 1]
def cuts : List Line :=
  [stopLine 1,stopLine 2,stopLine 3,stopLine 4,stopLine 5]
def baseFrame (j : ℕ) : List Line :=
  [⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,1,-low j⟩,⟨0,1,-roof j⟩]
def grid (j : ℕ) : List Line :=
  baseFrame j ++ cuts ++ if j < 6 then turns else []

-- The extra panel 6 contains just the seven knots and a dummy zero aperture.
def mesh : ℕ → List Node
  | 0 => [
      (0, 0),
      (0, 1/4),
      (1/6, 0),
      (1/6, 1/6),
      (1/6, 1/4),
      (1/4, 1/4),
      (1/3, 0),
      (1/3, 1/4),
      (7/20, 1/4),
      (3/8, 1/4),
      (2/5, 0),
      (2/5, 1/4),
      (1/2, 0),
      (1/2, 1/8),
      (1/2, 1/4),
      (3/5, 0),
      (2/3, 0),
      (2/3, 1/6),
      (2/3, 1/4),
      (5/6, 0),
      (5/6, 1/12),
      (5/6, 1/4),
      (1, 0),
      (1, 1/4)]
  | 1 => [
      (0, 1/4),
      (0, 1/3),
      (0, 3/8),
      (1/6, 1/4),
      (1/6, 1/3),
      (1/6, 3/8),
      (1/4, 1/4),
      (1/4, 3/8),
      (3/10, 3/8),
      (5/16, 3/8),
      (13/40, 3/8),
      (1/3, 1/4),
      (1/3, 1/3),
      (1/3, 3/8),
      (7/20, 1/4),
      (3/8, 1/4),
      (3/8, 3/8),
      (2/5, 1/4),
      (1/2, 1/4),
      (1/2, 1/3),
      (1/2, 3/8),
      (2/3, 1/4),
      (2/3, 1/3),
      (2/3, 3/8),
      (5/6, 1/4),
      (5/6, 1/3),
      (5/6, 3/8),
      (1, 1/4),
      (1, 1/3),
      (1, 3/8)]
  | 2 => [
      (0, 3/8),
      (0, 1/2),
      (1/6, 3/8),
      (1/6, 5/12),
      (1/6, 1/2),
      (1/5, 1/2),
      (1/4, 3/8),
      (1/4, 1/2),
      (3/10, 3/8),
      (3/10, 1/2),
      (5/16, 3/8),
      (13/40, 3/8),
      (1/3, 3/8),
      (1/3, 1/2),
      (3/8, 3/8),
      (1/2, 3/8),
      (1/2, 1/2),
      (2/3, 3/8),
      (2/3, 1/2),
      (5/6, 3/8),
      (5/6, 1/2),
      (1, 3/8),
      (1, 1/2)]
  | 3 => [
      (0, 1/2),
      (0, 29/50),
      (17/125, 29/50),
      (1/6, 1/2),
      (1/6, 13/24),
      (1/6, 29/50),
      (1/5, 1/2),
      (21/100, 29/50),
      (1/4, 1/2),
      (71/250, 29/50),
      (3/10, 1/2),
      (1/3, 1/2),
      (1/3, 29/50),
      (1/2, 1/2),
      (1/2, 29/50),
      (29/50, 29/50),
      (2/3, 1/2),
      (2/3, 29/50),
      (5/6, 1/2),
      (5/6, 29/50),
      (1, 1/2),
      (1, 29/50)]
  | 4 => [
      (0, 29/50),
      (0, 16/25),
      (11/125, 16/25),
      (17/125, 29/50),
      (1/6, 29/50),
      (1/6, 16/25),
      (9/50, 16/25),
      (21/100, 29/50),
      (34/125, 16/25),
      (71/250, 29/50),
      (1/3, 29/50),
      (1/3, 16/25),
      (1/2, 29/50),
      (1/2, 16/25),
      (29/50, 29/50),
      (16/25, 16/25),
      (2/3, 29/50),
      (2/3, 16/25),
      (5/6, 29/50),
      (5/6, 16/25),
      (1, 29/50),
      (1, 16/25)]
  | 5 => [
      (0, 16/25),
      (0, 7/10),
      (1/25, 7/10),
      (11/125, 16/25),
      (3/20, 7/10),
      (1/6, 16/25),
      (1/6, 2/3),
      (1/6, 7/10),
      (9/50, 16/25),
      (13/50, 7/10),
      (34/125, 16/25),
      (1/3, 16/25),
      (1/3, 7/10),
      (1/2, 16/25),
      (1/2, 7/10),
      (16/25, 16/25),
      (2/3, 16/25),
      (2/3, 2/3),
      (2/3, 7/10),
      (7/10, 7/10),
      (5/6, 16/25),
      (5/6, 7/10),
      (1, 16/25),
      (1, 7/10)]
  | _ => [
      (0, 0),
      (1/6, 0),
      (1/3, 0),
      (1/2, 0),
      (2/3, 0),
      (5/6, 0),
      (1, 0)]

theorem frame (j : ℕ) : Frame (grid j).toFinset (low j) (roof j) := by
  constructor
  · simp [grid,baseFrame]
  · simp [grid,baseFrame]
  · simp [grid,baseFrame]
  · simp [grid,baseFrame]
  · intro f hf
    simp only [grid,baseFrame,cuts,List.mem_toFinset,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hf
    rcases hf with (h | h) | h
    · rcases h with rfl|rfl|rfl|rfl <;> simp
    · rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [stopLine]
    · split at h
      · simp only [turns,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [turnLine]
      · exact (List.not_mem_nil h).elim

def allNodes (j : ℕ) : Bool :=
  decide ((mesh j).length ≤ 30) && fast (grid j) (mesh j) (low j) (roof j)

set_option maxHeartbeats 18000000
set_option maxRecDepth 6000
theorem audit0 : allNodes 0 = true := by decide +kernel
theorem audit1 : allNodes 1 = true := by decide +kernel
theorem audit2 : allNodes 2 = true := by decide +kernel
theorem audit3 : allNodes 3 = true := by decide +kernel
theorem audit4 : allNodes 4 = true := by decide +kernel
theorem audit5 : allNodes 5 = true := by decide +kernel
theorem audit6 : allNodes 6 = true := by decide +kernel

theorem pass {j : ℕ} (hj : j ≤ 6) :
    (mesh j).length ≤ 30 ∧ vertices (grid j) (mesh j) (low j) (roof j) = true := by
  have h : allNodes j = true := by
    have d : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact audit0
    · exact audit1
    · exact audit2
    · exact audit3
    · exact audit4
    · exact audit5
    · exact audit6
  simp only [allNodes,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fast_valid h.2⟩

end DD.Tile
