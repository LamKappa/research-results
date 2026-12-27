import Candidate.Offline2087.Rounds
import Candidate.Offline2087.MaskProgram
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Island
open scoped Offline2087.Program


theorem total_words {X Y : Type} {l : List X} {f : X → List Y} {n : Nat}
    (b : ∀ x∈l, (f x).length≤n) : (l.flatMap f).length≤l.length*n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have t := ih (fun _ m => b _ (.tail _ m))
    have r := b x (.head _)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul];omega

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    [Codec C] [Codec V] [Program.Indexed V]
def entryLimit (i w a : Nat) := i+((w+1)*a+1)+1
def pageLimit (i w a t m : Nat) := (entryLimit i w a+1)*(t*m)+1

theorem page_width {f : Field C V} (a : Regular f)
    (N M K : Nat) (S : Side V) (P : Query C V) (b : Book C V) :
    Bit.width (pages f N M K P S b)≤pageLimit (Bit.width (Program.universeOf V))
      (Bit.width (supplies f)) (capacity f) (candidates f S K).length
      (Blocks.menu f N M (joinPins K)).length := by
  let w := Bit.width (supplies f)
  let i := Bit.width (Program.universeOf V)
  let L := pages f N M K P S b
  have rows : L.length ≤ (candidates f S K).length*(Blocks.menu f N M (joinPins K)).length := by
    apply total_words
    intro x _
    rw [List.length_map]
    exact keep_size ..
  have one (x) (m : x∈L) : Bit.width x ≤ entryLimit i w (capacity f) := by
    obtain ⟨t,h,p⟩ := List.mem_flatMap.mp m
    obtain ⟨g,d,rfl⟩ := List.mem_map.mp p
    have t₀ := Program.side_bound t
    have count := keep_width a d
    have size : Bit.width g≤(w+1)*g.length+1 := width_list (fun e _ => width_mem (a.edge e))
    rw [width_pair]
    exact Nat.add_le_add (Nat.add_le_add t₀ (Nat.le_trans size
      (Nat.add_le_add (Nat.mul_le_mul_left _ count) (Nat.le_refl _)))) (Nat.le_refl _)
  exact Nat.le_trans (width_list one)
    (Nat.add_le_add (Nat.mul_le_mul_left _ rows) (Nat.le_refl _))

theorem run_width {f : Field C V} (a : Regular f)
    (N M K : Nat) (S : Side V) (P : Query C V) (n : Nat) :
    Bit.width (run f N M K P S n)≤pageLimit (Bit.width (Program.universeOf V))
      (Bit.width (supplies f)) (capacity f) (candidates f S K).length
      (Blocks.menu f N M (joinPins K)).length := by
  cases n with
  | zero => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ n => exact page_width a _ _ _ _ _ (run f N M K P S n)
end Offline2087.Blocks
