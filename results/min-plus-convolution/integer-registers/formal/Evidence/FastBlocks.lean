import Evidence.FastProduct

/-! Input splitting and output overlap. The padded coefficient dimension h is
twice the transform dimension. Thus an unreduced block product lies entirely
in the lower half, including the final nonempty block. -/
namespace Evidence.Fast
open Net
variable {p h d b n : ℕ} [NeZero h] [NeZero n]

def scatter (p n d h b : ℕ) [NeZero h] [NeZero n] :
    Net p (Fin n) (Ix d h) :=
  .row 1 fun z _ =>
    if e : z.2.val < b ∧ z.1.val*b+z.2.val < n then
      (⟨z.1.val*b+z.2.val,e.2⟩,1)
    else (0,0)

omit [NeZero n] in
theorem quotient {i j r : ℕ} (hr : r < b) :
    j*b+r = i ↔ j = i/b ∧ r = i%b := by
  have hb : 0 < b := by omega
  constructor
  · rintro rfl
    rw [Nat.mul_comm j b,Nat.mul_add_div hb,Nat.mul_add_mod,
      Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr,Nat.add_zero]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _

theorem scatter_spike (i : Fin n) (hb : 0 < b) (hb' : b ≤ h) :
    (scatter p n d h b).short (pulse p i) =
      spike (d:=d) p (i.val/b) (↑(i.val%b):ZMod h) := by
  funext z
  have hm : i.val%b < b := Nat.mod_lt _ hb
  have hx : z.2=(↑(i.val%b):ZMod h) ↔ z.2.val=i.val%b := by
    rw [← (ZMod.val_injective h).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt (hm.trans_le hb')]
  simp only [scatter,short,eval,Fin.sum_univ_one,spike,dot,hx,id_eq]
  split
  · rename_i e
    simp only [one_mul,pulse,← Fin.val_inj,quotient e.1]
    split <;> simp_all
  · rename_i e
    rw [zero_mul]
    by_cases hi : z.1.val=i.val/b
    · have hv : z.2.val ≠ i.val%b := by
        intro he
        exact e ⟨he.symm ▸ hm,((quotient (he.symm ▸ hm)).mpr ⟨hi,he⟩).trans_lt i.isLt⟩
      simp [hv]
    · simp [hi]

def joinKey (d h b : ℕ) (t u : ℕ) : Ix d h :=
  (⟨(t/b-u)%2^d,Nat.mod_lt _ (by positivity)⟩,(↑(t%b+b*u) : ZMod h))

def join (p n d h b : ℕ) [NeZero h] :
    Net p (Ix d h) (Fin (n+n)) :=
  .row 2 fun t u => (joinKey d h b t.val u.val,
    if u.val ≤ t.val/b then ((2:ZMod p)^d)⁻¹ else 0)

omit [NeZero n] in
theorem signed_small (p : ℕ) (hm : h=2^d+2^d) {a t : ℕ}
    (ha : a < 2^d) (ht : t < 2^d) :
    signedDot p (↑(2^d:ℕ):ZMod h) a t = if t=a then 1 else 0 := by
  have hv : ∀ z : ℕ, z<h → (z:ZMod h).val=z :=
    fun _ hz => (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt hz)
  have e : (t:ZMod h)=(a:ZMod h) ↔ t=a := by
    rw [← (ZMod.val_injective h).eq_iff,hv t (by omega),hv a (by omega)]
  have g : (t:ZMod h)≠(a:ZMod h)+↑(2^d:ℕ) := by
    rw [← Nat.cast_add,← (ZMod.val_injective h).ne_iff,hv _ (by omega),hv _ (by omega)]
    omega
  simp only [signedDot,dot,e,ite_eq_right g,sub_zero]

omit [NeZero n] in
theorem overlap {i a t : ℕ} (hb : 0 < b) (ha : a < 2*b) :
    i*b+a=t ↔ (t/b=i ∧ t%b=a) ∨ (1≤t/b ∧ t/b-1=i ∧ t%b+b=a) := by
  have hr := Nat.mod_lt t hb
  by_cases hu : a<b
  · rw [quotient hu]; omega
  · have e : i*b+a = (i+1)*b+(a-b) := by rw [Nat.succ_mul]; omega
    rw [e,quotient (by omega : a-b<b)]; omega

omit [NeZero n] in
theorem divide_lt {t : ℕ} (hb : 0 < b) (ht : t < n+n)
    (hn : n ≤ b*b) (hm : 2^d = 2*b) : t/b < 2^d := by
  rw [Nat.div_lt_iff_lt_mul hb,hm,Nat.mul_assoc]
  omega

def signal (p d h i a : ℕ) (z : Ix d h) :=
  if z.1.val=i then (2:ZMod p)^d*signedDot p (↑(2^d:ℕ):ZMod h) a z.2 else 0

omit [NeZero n] in
theorem join_bit [Fact p.Prime] (hp : (2:ZMod p) ≠ 0)
    (hm : h=2^d+2^d) (hf : 2^d = 2*b)
    {a i t u : ℕ} (ha : a < 2^d) (ht : t/b < 2^d) (hu : u < 2) :
    (if u ≤ t/b then ((2:ZMod p)^d)⁻¹ else 0) *
      signal p d h i a (joinKey d h b t u) =
    if u ≤ t/b ∧ t/b-u=i ∧ t%b+b*u=a then 1 else 0 := by
  have hb : 0 < b := by
    have : 0 < 2^d := by positivity
    omega
  have hr : t%b < b := Nat.mod_lt _ hb
  have hal : t%b+b*u < 2^d := by
    rcases show u=0 ∨ u=1 from by omega with rfl|rfl <;> simp <;> omega
  simp only [signal,joinKey,Nat.mod_eq_of_lt (by omega : t/b-u < 2^d),
    signed_small p hm ha hal]
  by_cases e : u ≤ t/b
  · by_cases g : t/b-u=i
    · simp [e,g,inv_mul_cancel₀ (pow_ne_zero d hp)]
    · simp [e,g]
  · simp [e]

omit [NeZero n] in
theorem join_signal [Fact p.Prime] (hp : (2:ZMod p) ≠ 0)
    (hm : h=2^d+2^d) (hf : 2^d = 2*b) (hn : n ≤ b*b)
    {a i : ℕ} (ha : a < 2^d) (t : Fin (n+n)) :
    (join p n d h b).short (signal p d h i a) t =
      if i*b+a=t.val then 1 else 0 := by
  have hb : 0 < b := by
    have : 0 < 2^d := by positivity
    omega
  have ht := divide_lt hb t.isLt hn hf
  simp only [join,short,eval,Fin.sum_univ_two,id_eq,Fin.val_zero,Fin.val_one,
    join_bit hp hm hf ha ht (show 0<2 by decide),
    join_bit hp hm hf ha ht (show 1<2 by decide)]
  simp only [Nat.zero_le,true_and,Nat.sub_zero,mul_zero,mul_one,Nat.add_zero,
    overlap hb (show a<2*b by omega)]
  split <;> split <;> split <;> first | omega | simp

end Evidence.Fast
