import Word3.ProbeCoset

/-! Direct-mask coordinates, valid also for binary names outside the
last interval. Static bits determine the right bucket. The free direct
bits translate a dictionary key independently of the receiving records. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Probe
open Orbit Finset
open scoped Classical

variable {n p d : ℕ} (g : Binary n)

abbrev Static := {i : Fin n // g i = 0} → ZMod 2
abbrev Toggle := {i : Fin n // g i ≠ 0} → ZMod 2

def still (x : Binary n) : Static g := fun i => x i.1
def bits (x : Binary n) : Toggle g := fun i => x i.1
def combine (m : Static g) (u : Toggle g) : Binary n :=
  fun i => if hi : g i = 0 then m ⟨i,hi⟩ else u ⟨i,hi⟩
def fixedBits (m : Static g) := combine g m 0
def freeBits (u : Toggle g) := combine g 0 u

@[simp] theorem combine_still (m : Static g) (u : Toggle g) : still g (combine g m u) = m := by
  funext i
  simp [still,combine,i.2]

@[simp] theorem combine_bits (m : Static g) (u : Toggle g) : bits g (combine g m u) = u := by
  funext i
  simp [bits,combine,i.2]

@[simp] theorem combine_of (x : Binary n) : combine g (still g x) (bits g x) = x := by
  funext i
  unfold combine
  split <;> rfl

theorem static_count : Fintype.card (Static g) = 2^(n-Shifts.weight g) := by
  have he : Fintype.card {i // g i ≠ 0} = Shifts.weight g := by
    rw [Fintype.card_subtype,card_filter,Shifts.weight]
    exact sum_congr rfl fun i _ => by by_cases h : g i = 0 <;> simp [h]
  rw [Fintype.card_fun,ZMod.card,←he,Fintype.card_subtype_compl,Fintype.card_fin]
  have hh : Fintype.card {i // g i = 0} ≤ n :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  rw [Nat.sub_sub_self hh]

theorem toggle_count : Fintype.card (Toggle g) = 2^Shifts.weight g := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_subtype,card_filter,Shifts.weight]
  congr 1
  exact sum_congr rfl fun i _ => by by_cases h : g i = 0 <;> simp [h]

private theorem separated (m : Static g) (u : Toggle g) (i : Fin n) :
    (combine g m u i).val = (fixedBits g m i).val + (freeBits g u i).val := by
  unfold fixedBits freeBits combine
  split <;> simp

theorem digit_split (g : Name p d) (m : Static g) (u : Toggle g) :
    digitRaw p (combine g m u) = digitRaw p (fixedBits g m) + digitRaw p (freeBits g u) := by
  funext i
  simp only [digitRaw,weightOf,blockBits,Pi.add_apply,←Nat.cast_add,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← add_mul]
  exact congrArg (· * 2^j.val) (separated g m u _)

private theorem val_add (x y : ZMod 2) :
    x.val + (x+y).val = y.val + (if y = 0 then x.val + x.val else 0) := by
  revert x y
  decide +kernel

theorem bit_sum (x : Binary n) (i : Fin n) :
    (x i).val + ((x+g) i).val = (g i).val + (fixedBits g (still g x) i).val +
      (fixedBits g (still g x) i).val := by
  rw [Pi.add_apply,val_add]
  unfold fixedBits combine
  split <;> simp [still,add_assoc]

theorem raw_sum (g x : Name p d) :
    digitRaw p x + digitRaw p (x+g) =
      digitRaw p g + digitRaw p (fixedBits g (still g x)) + digitRaw p (fixedBits g (still g x)) := by
  funext i
  simp only [digitRaw,weightOf,blockBits,Pi.add_apply,←Nat.cast_add,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [←add_mul,←add_mul,←add_mul]
  exact congrArg (· * 2^j.val) (bit_sum g x _)

def pairCode (τ : Origin d) (g : Name p d) (m : Static g) :=
  bias p τ + bias p τ + digitRaw p g + digitRaw p (fixedBits g m) + digitRaw p (fixedBits g m)

theorem eq28 (τ : Origin d) (g x : Name p d) :
    dig p τ x + dig p τ (x+g) = pairCode τ g (still g x) := by
  unfold dig pairCode
  rw [add_add_add_comm,raw_sum]
  abel

variable [Fact p.Prime]

theorem two_ne (hp : 4 < p) : (2:ZMod p) ≠ 0 := by
  have he := ZMod.val_natCast_of_lt (show 2<p by omega)
  norm_num at he
  intro h
  rw [h,ZMod.val_zero] at he
  omega

theorem double_right (hp : 4 < p) (e z : Direct p d) :
    right e z + right e z = z-e := by
  funext i
  change (z i - e i)/2 + (z i - e i)/2 = z i - e i
  rw [←two_mul,mul_div_cancel₀ _ (two_ne hp)]

theorem right_iff (hp : 4 < p) (e z b : Direct p d) :
    right e z = b ↔ z = e + (b+b) := by
  constructor
  · intro h
    rw [←h,double_right hp,add_sub_cancel]
  · intro h
    subst z
    funext i
    simp only [right,Pi.add_apply,add_sub_cancel_left]
    rw [←two_mul,mul_div_cancel_left₀ _ (two_ne hp)]

def firstDirect (τ : Origin d) (r : Direct p d) (x : Name p d) := r+r-dig p τ x

def wanted (τ : Origin d) (g : Name p d) (r : Direct p d) (m : Static g) :=
  right (r+r) (pairCode τ g m)

theorem wanted_eq (hp : 4 < p) (τ : Origin d) (g : Name p d) (r : Direct p d) (x : Name p d) :
    wanted τ g r (still g x) = right (firstDirect τ r x) (dig p τ (x+g)) := by
  rw [wanted,right_iff hp,←eq28,double_right hp]
  unfold firstDirect
  abel

theorem wanted_inj (hp : 4 < p) (τ : Origin d) (g : Name p d) (r : Direct p d) :
    Function.Injective (wanted τ g r) := by
  intro a b e
  have he := (right_iff hp _ _ _).mp e
  rw [wanted,double_right hp] at he
  have hd : digitRaw p (fixedBits g a) = digitRaw p (fixedBits g b) := by
    have h0 : digitRaw p (fixedBits g a) + digitRaw p (fixedBits g a) =
        digitRaw p (fixedBits g b) + digitRaw p (fixedBits g b) := by
      unfold pairCode at he
      rw [add_sub_cancel] at he
      simp only [add_assoc] at he
      exact add_left_cancel (add_left_cancel (add_left_cancel he))
    funext i
    have hi := congrFun h0 i
    rw [Pi.add_apply,Pi.add_apply,←two_mul,←two_mul] at hi
    exact mul_left_cancel₀ (two_ne hp) hi
  simpa only [fixedBits,combine_still] using congrArg (still g) (digitRaw_inj hd)

/-- No validity test is used in this nonzero-residual argument. -/
theorem mismatch (hp : 4 < p) (τ : Origin d) {g : Name p d} (hg : g ≠ 0)
    (r : Direct p d) (x : Name p d) :
    firstDirect τ r x + wanted τ g r (still g x) ≠ r := by
  rw [wanted_eq hp]
  intro he
  have hx := (right_iff hp (firstDirect τ r x) (dig p τ (x+g)) (r-firstDirect τ r x)).mp
    (eq_sub_iff_add_eq'.mpr he)
  unfold firstDirect at hx
  have hh := dig_inj τ (show dig p τ (x+g) = dig p τ x by rw [hx]; abel)
  exact hg (add_left_cancel (show x + g = x + 0 by rw [add_zero,hh]))

end Word3.Probe
