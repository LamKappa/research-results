import RealT4.Materialize

/-! A flat stream of independent fair bits suffices. The list of all possible
strings is used only in the finite expectation, never in the source program. -/
namespace RealT4.Flip
open RealT4.Schedule RealT4.Probability

def chunks (h : ℕ) : ℕ → List Bool → Random.Tape
  | 0, _ => []
  | r+1, l => l.take h :: chunks h r (l.drop h)

theorem chunks_ok {h r : ℕ} {l : List Bool} (hl : l.length=h*r) :
    chunks h r l ∈ tapes h r ∧ (chunks h r l).flatten=l := by
  induction r generalizing l with
  | zero =>
    have he : l=[] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst l;exact ⟨List.mem_singleton_self _,rfl⟩
  | succ r ih =>
    rw [Nat.mul_succ] at hl
    obtain ⟨ht,he⟩ := ih (l:=l.drop h) (by rw [List.length_drop];omega)
    obtain ⟨hc,hw⟩ := tapes_mem.mp ht
    rw [chunks,tapes_mem,List.flatten_cons,he,List.take_append_drop]
    refine ⟨⟨by simp [hc],?_⟩,rfl⟩
    intro w h₁
    rcases List.mem_cons.mp h₁ with rfl|h₁
    · rw [List.length_take];omega
    · exact hw _ h₁

noncomputable section

def draws (n : ℕ) := heightOut n * countOut n
def rows (n : ℕ) := chunks (heightOut n) (countOut n)
def space (n : ℕ) := bitsOf (draws n)
def supply (n : ℕ) (bits : ℕ → Bool) := (List.range (draws n)).map bits

theorem draws_eq (n : ℕ) : draws n=nBits n := by rw [draws,height_eq,Schedule.count_eq,nBits]
theorem space_ok (n : ℕ) :
    (space n).Nodup ∧ (space n).length=2^draws n ∧ 0 < (space n).length ∧
    ∀ l, l ∈ space n ↔ l.length=draws n :=
  ⟨packets_nd (by decide : [false,true].Nodup) _,bits_len _,
    (Nat.pow_pos (by decide : 0 < 2)).trans_eq (bits_len _).symm,fun _ => bits_mem⟩

theorem supply_ok (n : ℕ) (bits : ℕ → Bool) : supply n bits ∈ space n :=
  bits_mem.mpr (by simp [supply])

theorem prefix_only {n : ℕ} {u v : ℕ → Bool} (eq : ∀ i < draws n, u i=v i) :
    supply n u=supply n v :=
  List.map_congr_left (fun i hi => eq i (List.mem_range.mp hi))

theorem flat {n : ℕ} {l : List Bool} (hl : l∈space n) :
    rows n l ∈ plans n ∧ (rows n l).flatten=l :=
  chunks_ok ((space_ok n).2.2.2 l |>.mp hl)

theorem perm (n : ℕ) : ((space n).map (rows n)).Perm (plans n) := by
  have hnd := (space_ok n).1.map_on (f:=rows n) (by
    intro s hs t ht e
    exact (flat hs).2.symm.trans ((congrArg List.flatten e).trans (flat ht).2))
  apply List.Subperm.perm_of_length_le
  · apply hnd.subperm
    intro w hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    exact (flat hs).1
  · rw [List.length_map,(space_ok n).2.1,draws_eq,plans_eq,paths_size]

end
end RealT4.Flip
