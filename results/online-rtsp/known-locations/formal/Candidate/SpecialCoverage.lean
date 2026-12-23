import Candidate.BoundarySkip
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


def postpone : Code := ⟨1,0,0,0,0,false⟩

theorem corner_all (s : Corner p X) (h w : Rat) : Enabled 0 cornerCodes p h X w := by
  have small : (endpoint 0).t=0 := by decide +kernel
  have large : (endpoint 10000).t=1 := by decide +kernel
  obtain ⟨k0,v0,e0⟩ := end_param (h:=h) (w:=w) s 0 Rat.le_refl (by decide +kernel) small
  obtain ⟨k1,v1,e1⟩ := end_param (h:=h) (w:=w) s 1 (by decide +kernel) Rat.le_refl large
  obtain ⟨l,b,x,y⟩ := s
  have z : Corner p X := ⟨l,b,x,y⟩
  have starting : pivot<p := by unfold pivot;grind
  have first : postpone.OK p X := by simp [postpone,Code.OK,starting]
  have fixed : settles.OK p X := by simp [settles,Code.OK]
  constructor
  · change ∀ c ∈ [postpone,settles,endpoint 0,endpoint 10000], c.OK p X
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨first,fixed,k0,k1⟩
  by_cases low : h ≤ 13/100
  · exact ⟨postpone,.head _,corner_near z low⟩
  by_cases high : 18/100 ≤ h
  · exact ⟨settles,.tail _ (.head _),corner_rich z high⟩
  by_cases light : w ≤ 63/100
  · have v : delayed (p-1*X) (1-X)=p-X := by unfold delayed;grind
    refine ⟨endpoint 10000,.tail _ (.tail _ (.tail _ (.head _))),?_⟩
    rw [e1]
    exact unit_wins z light (by grind) (v1.trans v)
  · refine ⟨endpoint 0,.tail _ (.tail _ (.head _)),?_⟩
    rw [e0]
    by_cases room : p ≤ (1-X)/2
    · have v : delayed (p-0*X) (1-X)=p := by unfold delayed;grind
      exact skip_wins z (by grind) (by grind) (v0.trans v) room
    · have v : delayed (p-0*X) (1-X)=(1-X)/2 := by unfold delayed;grind
      have eq : (endpoint 0).tail p X=1/2 := by
        apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ (show 0<1-X by grind) <;>
          rw [v0,v] <;> grind
      rw [eq]
      exact skip_clipped z (by grind) (by grind) (by grind)

theorem at_special {i : Nat} (tag : i=0)
    (p0 : 1/2-1/2048 ≤ p) (X1 : X ≤ 1/1024) (live : Situation p h X w) :
    Enabled i cornerCodes p h X w := by
  rw [tag];exact corner_all ⟨by grind,live.room,live.live,X1⟩ _ _

end OnlineRTSP.Listing
