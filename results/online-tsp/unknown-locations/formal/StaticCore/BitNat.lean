import StaticCore.BitLists
namespace OnlineRTSP.Bit
open Stack

def binary (n : Nat) : Bits := if n=0 then [] else little n (digits n)
instance natCode : Codec Nat := ⟨fun n => encode (binary n)⟩

theorem binary_correct (n : Nat) : unLittle (binary n) = n := by
  rw [binary];split
  · subst n;rfl
  · exact little_correct n _ (fits n)

theorem binary_length (n : Nat) :
    (binary n).length ≤ digits n ∧ digits n ≤ (binary n).length+1 := by
  rw [binary];split
  · subst n;decide
  · rw [little_size];omega

theorem binary_lt (n : Nat) : n<2^(binary n).length := by
  have := unLittle_fits (binary n)
  rwa [binary_correct] at this

theorem width_bits_nat (u : Bits) : u.length+1 ≤ width u ∧ width u ≤ 4*u.length+1 :=
  tree_width _

theorem width_nat (n : Nat) : digits n ≤ width n ∧ width n ≤ 4*digits n+1 := by
  have := width_bits_nat (binary n);have := binary_length n
  change digits n ≤ width (binary n) ∧ width (binary n) ≤ _
  omega

theorem digits_shift {n : Nat} (pos : n≠0) (b : Bool) :
    digits ((if b then 1 else 0)+2*n)=digits n+1 := by
  have h := (Nat.log2_eq_iff pos).mp rfl
  have ne : (if b then 1 else 0)+2*n≠0 := by omega
  unfold digits
  suffices r : ((if b then 1 else 0)+2*n).log2=n.log2+1 by rw [r]
  rw [Nat.log2_eq_iff ne,Nat.pow_succ _ (n.log2+1),Nat.pow_succ]
  rw [Nat.pow_succ] at h
  split <;> omega

def grow (n : Nat) (b : Bool) := (if b then 1 else 0)+2*n

theorem grow_eq (n : Nat) (b : Bool) :
    binary (grow n b) = if b then true :: binary n
      else if n=0 then [] else false::binary n := by
  by_cases e : n=0
  · subst n;cases b <;> decide
  have ne : grow n b≠0 := by unfold grow;omega
  have h : digits (grow n b)=digits n+1 := digits_shift e b
  have d : grow n b/2=n := by unfold grow;split <;> omega
  have v : decide (grow n b%2=1)=b := by
    cases b
    · exact decide_eq_false (by simp [grow])
    · exact decide_eq_true (by simp [grow])
  simp only [binary,ne,e,ite_false,h,little,v,d]
  cases b <;> rfl

theorem binary_pos {n : Nat} (ne : n ≠ 0) :
    binary n = decide (n%2=1) :: binary (n/2) := by
  have h : grow (n/2) (decide (n%2=1)) = n := by simp only [grow,decide_eq_true_eq];split <;> omega
  have u := grow_eq (n/2) (decide (n%2=1))
  rw [h] at u
  simp only [decide_eq_true_eq] at u
  split at u
  · rename_i b;rw [u,decide_eq_true b]
  · rename_i b;rw [u,decide_eq_false b,ite_eq_right (by omega)]

theorem binary_zero (n : Nat) : (binary n).isEmpty = decide (n=0) := by
  by_cases e : n=0
  · subst n;rfl
  · rw [binary_pos e,decide_eq_false e];rfl

theorem binary_low (n : Nat) : (binary n).headD false=decide (n%2=1) := by
  by_cases e : n=0
  · subst n;rfl
  · rw [binary_pos e];rfl

theorem binary_tail (n : Nat) : (binary n).tail=binary (n/2) := by
  by_cases e : n=0
  · subst n;rfl
  · rw [binary_pos e];rfl

variable {I : Type} {N : I → Nat} {s : I → Expr} {a : I → Nat} {b : I → Bool}

theorem Ready.binary (h : Ready N s a) : Ready N s (fun i => binary (a i)) := h
theorem Ready.half (h : Ready N s a) : Ready N s (fun i => a i/2) :=
  h.binary.tail.recode (fun i => congrArg encode (binary_tail (a i)))
theorem Ready.parity (h : Ready N s a) : Ready N s (fun i => decide (a i%2=1)) :=
  (h.binary.headD (h.const false)).same (fun i => binary_low (a i))
theorem Ready.zero (h : Ready N s a) : Ready N s (fun i => decide (a i=0)) :=
  h.binary.isEmpty.same (fun i => binary_zero (a i))

theorem Ready.grow (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => Bit.grow (a i) (b i)) := by
  have q := g.ite ((h.const true).cons h.binary)
    (h.zero.ite (h.nil Bool) ((h.const false).cons h.binary))
  exact q.recode (fun i => congrArg encode (by simpa using (grow_eq (a i) (b i)).symm :
    _ = Bit.binary (Bit.grow (a i) (b i))))

theorem Ready.digits (h : Ready N s a) : Bounded N (fun i => OnlineRTSP.digits (a i)) :=
  h.bound.le (fun i => (width_nat (a i)).1)

end OnlineRTSP.Bit
