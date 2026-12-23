import Candidate.ExitWidth
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

def fullCap : Nat := 2^132
def depthCap : Nat → Nat
  | 0 => fullCap
  | n+1 => fullCap+32*depthCap n

/-- The next credit and absolute clock each use just one copy of the old
coordinate and a linear allowance involving the current nominal balance.
The balance itself gets an allowance independent of all three coordinates. -/
structure Increase {V : Type} (k M : Nat) (time b H : Rat) (a : Output V) : Prop where
  clock : width a.1.1 ≤ width time+k*(M+width b)
  budget : width a.2.2.1 ≤ width b+k*M
  credit : width a.2.2.2.1 ≤ width H+k*(M+width b)

theorem cap_large (n : Nat) : 16≤depthCap n := by
  cases n <;> rw [depthCap] <;> have v : 16≤fullCap := by decide +kernel
  all_goals omega

theorem expand_width {k M n b b' t t' x l : Nat}
    (size : n≤16*M) (money : b'≤b+4*M) (shift : t'≤t+4*(M+b))
    (up : x≤t'+k*(n+b')) (top : l=fullCap+32*k) : x≤t+l*(M+b) := by
  have f : 4≤fullCap := by decide +kernel
  have d := Nat.mul_le_mul_right (M+b) f
  have z := Nat.mul_le_mul_left k (show n+b'≤32*(M+b) by omega)
  rw [←Nat.mul_assoc,Nat.mul_comm k 32] at z
  rw [top,Nat.add_mul];omega

theorem expand_money {k M n b b' x l : Nat}
    (size : n≤16*M) (money : b'≤b+4*M)
    (up : x≤b'+k*n) (top : l=fullCap+32*k) : x≤b+l*M := by
  have f : 4≤fullCap := by decide +kernel
  have d := Nat.mul_le_mul_right M f
  have z := Nat.mul_le_mul_left k (show n≤32*M by omega)
  rw [←Nat.mul_assoc,Nat.mul_comm k 32] at z
  rw [top,Nat.add_mul];omega

omit [DecidableEq V] in
theorem Increase.earlier (h : Increase (depthCap n) N T B K out)
    (size : N≤16*M) (money : width B≤width b+4*M)
    (delay : width T≤width time+4*(M+width b)) (claim : width K≤width H+4*(M+width b)) :
    Increase (depthCap (n+1)) M time b H out :=
  ⟨expand_width size money delay h.clock (by rw [depthCap]),
   expand_money size money h.budget (by rw [depthCap]),
   expand_width size money claim h.credit (by rw [depthCap])⟩

omit [DecidableEq V] in
theorem Increase.prepend (h : Increase L M time b H out) (z : Refill.Payment V) :
    Increase L M time b H (Listing.prepend z out) := ⟨h.clock,h.budget,h.credit⟩

omit [DecidableEq V] in
theorem Increase.extra (h : Increase fullCap M time b H out) (n : Nat) :
    Increase (depthCap (n+1)) M time b H out := by
  have v : fullCap≤depthCap (n+1) := by rw [depthCap];omega
  have := Nat.mul_le_mul_right (M+width b) v;have := Nat.mul_le_mul_right M v
  obtain ⟨a,b,c⟩ := h;constructor <;> omega

end OnlineRTSP.Listing

