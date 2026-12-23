import Candidate.MeterHeight
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

def limb (k : Nat) := 8^(k+1)

/-- Nominal offsets and prices are bounded independently of the wall clock. -/
def RecordedSize {V : Type} (t : Rat) (N : Nat) (q : Refill.Tour V) :=
  width q.1.1≤width t+N ∧ ∀ c ∈ q.2, width c.1+width c.2.2≤N

theorem limb_pos (k : Nat) : 1≤limb k := Nat.pow_pos (by decide : 0<8)
theorem limb_next (k : Nat) : limb (k+1)=8*limb k := by
  rw [limb,limb,Nat.pow_succ,Nat.mul_comm]

theorem limb_cover {N K J : Nat} (n : N≤J*4) (k : K≤J*3) (m : Nat) :
    K+limb m*N ≤ limb (m+1)*J := by
  have v := Nat.mul_le_mul_left (limb m) n
  have p := Nat.mul_le_mul_right J (limb_pos m)
  rw [←Nat.mul_assoc] at v
  rw [limb_next,Nat.mul_assoc];omega

theorem Scale.seq_sizes (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    (c : 0≤q) (h0 : q≤1) (π : V → Rat) (n : Nat) (time r b : Rat) :
    RecordedSize time (limb n*(M+width q+width r+width b))
      (Refill.sequence d pool o q π n left time r b) := by
  induction n generalizing time r b left with
  | zero => simp [Refill.sequence,RecordedSize]
  | succ n ih =>
    let z := Refill.round d pool o left q r π time
    have ⟨bound,next⟩ := v.round_duration st c h0 π time r
    have a := ih (time:=z.1) (r:=(1-q)*r) (b:=b+q*r) next
    let D := M+width q+width r+width b
    let E := M+width q+width ((1-q)*r)+width (b+q*r)
    have n0 := v.large
    have ds : E ≤ D*4 := by
      have := rat_limits.2.1
      have := width_sub 1 q;have := width_mul (1-q) r
      have := width_add b (q*r);have := width_mul q r
      unfold E D;omega
    have floor := v.prices o left π time
    have k := limb_cover ds (K:=D+1) (by unfold D;omega) n
    change RecordedSize time (limb (n+1)*D) _
    have co : width z.1 ≤ width time+D+1 := by unfold z D;omega
    let g := Refill.sequence d pool o q π n z.2.2 z.1 ((1-q)*r) (b+q*r)
    change RecordedSize z.1 (limb n*E) g at a
    refine ⟨?_,?_⟩
    · change width g.1.1 ≤ width time+limb (n+1)*D
      have := a.1;omega
    · intro e mem
      change e∈(b,time,Refill.quote d pool o left π time)::g.2 at mem
      rcases List.mem_cons.mp mem with rfl|e
      · change width b+width (Refill.quote d pool o left π time) ≤ _
        unfold D at *;omega
      · have := a.2 _ e;omega

end OnlineRTSP.Listing

