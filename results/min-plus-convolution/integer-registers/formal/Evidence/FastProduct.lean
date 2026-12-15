import Evidence.FastButterfly

/-! A kernel family maps one fixed vector to the linear circuit used on
the variable vector. It suffices to test the construction on two impulses
and to prove commutativity by induction on the subcircuits. -/
namespace Evidence.Fast
open Net
variable {p n h : ℕ}

abbrev Vec (p n : ℕ) := Fin n → ZMod p
abbrev Family (p n : ℕ) := Vec p n → Net p (Fin n) (Fin (n+n))

def pulse (p : ℕ) (i j : Fin n) : ZMod p := if j=i then 1 else 0

def ordinary (x y : Vec p n) (t : Fin (n+n)) :=
  ∑ i, ∑ j, if i.val+j.val=t.val then x i*y j else 0

def Correct (f : Family p n) : Prop := ∀ x y t, (f y).short x t = ordinary x y t

theorem commute {f : Family p n} (hf : Correct f) (x y : Vec p n) :
    (f y).short x = (f x).short y := by
  funext t
  rw [hf,hf,ordinary,ordinary,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm,mul_comm]

theorem pulses {f : Family p n} (hf : Correct f) (i j : Fin n) (t : Fin (n+n)) :
    (f (pulse p j)).short (pulse p i) t = if i.val+j.val=t.val then 1 else 0 := by
  rw [hf,ordinary,Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [pulse]
    · intro k _ h; simp [pulse,h]
    · simp
  · intro k _ h; simp [pulse,h]
  · simp

theorem ext_pulses {f : Family p n}
    (hc : ∀ x y, (f y).short x = (f x).short y)
    (hp : ∀ (i j : Fin n) (t : Fin (n+n)),
      (f (pulse p j)).short (pulse p i) t = if i.val+j.val=t.val then 1 else 0) :
    Correct f := by
  have expand (x y : Vec p n) (t : Fin (n+n)) :
      (f y).short x t = ∑ i, x i*(f y).short (pulse p i) t := by
    simpa [pulse,short,mul_ite] using Net.eval_sum id (f y) x (pulse p) t
  intro x y t
  rw [expand,ordinary]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc,expand,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hp,Nat.add_comm]
  split <;> simp

def direct (p n : ℕ) : Family p n :=
  fun y => .row n fun t i => (i, if h : i.val ≤ t.val ∧ t.val-i.val < n
    then y ⟨t.val-i.val,h.2⟩ else 0)

theorem direct_ok (p n : ℕ) : Correct (direct p n) := by
  intro x y t
  simp only [direct,short,eval,id_eq,ordinary]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val ≤ t.val ∧ t.val-i.val < n
  · let j : Fin n := ⟨t.val-i.val,h.2⟩
    have e : i.val+j.val=t.val := by change i.val+(t.val-i.val)=t.val; omega
    rw [dite_eq_left h,Finset.sum_eq_single j]
    · rw [ite_eq_left e,mul_comm]
    · intro k _ hk
      have := mt Fin.ext hk
      exact ite_eq_right (by omega)
    · simp
  · rw [dite_eq_right h,zero_mul]
    symm
    exact Finset.sum_eq_zero (fun j _ => ite_eq_right (by omega))

/-- A row containing at most two input positions whose ordinary sum
aliases the chosen cyclic coordinate. -/
def wrap [NeZero h] (p : ℕ) : Net p (Fin (h+h)) (ZMod h) :=
  mix (fun t => ⟨t.val,by have := t.val_lt; omega⟩)
    (fun t => ⟨t.val+h,by have := t.val_lt; omega⟩) (fun _ => 1)

def point [NeZero h] (f : Family p h) (y : ZMod h → ZMod p) :
    Net p (ZMod h) (ZMod h) :=
  .seq (wire fun i : Fin h => (i.val:ZMod h))
    (.seq (f fun i => y (i.val:ZMod h)) (wrap p))

theorem short_seq {A B C : Type} (f : Net p A B) (g : Net p B C) (x : A → ZMod p) :
    (f.seq g).short x = g.short (f.short x) := rfl

theorem point_short [NeZero h] (f : Family p h) (x y : ZMod h → ZMod p) :
    (point f y).short x = (wrap p).short
      ((f fun i => y i.val).short fun i => x i.val) := by
  rw [point,short_seq,short_seq]
  simp only [funext (wire_short (fun i : Fin h => (i.val:ZMod h)) x)]

theorem point_comm [NeZero h] {f : Family p h} (hf : Correct f)
    (x y : ZMod h → ZMod p) : (point f y).short x = (point f x).short y := by
  rw [point_short,point_short,commute hf]

theorem dot_fin [NeZero h] (a : ZMod h) :
    (fun t : Fin h => dot p a (t.val:ZMod h)) = pulse p ⟨a.val,a.val_lt⟩ := by
  funext t
  have ht : (t.val:ZMod h) = a ↔ t = ⟨a.val,a.val_lt⟩ := by
    constructor
    · intro e
      apply Fin.ext
      simpa [ZMod.val_natCast,Nat.mod_eq_of_lt t.isLt] using congrArg ZMod.val e
    · rintro rfl
      exact ZMod.natCast_zmod_val _
  simp only [dot,pulse,ht]

theorem point_dot [NeZero h] {f : Family p h} (hf : Correct f) (a b t : ZMod h) :
    (point f (dot p b)).short (dot p a) t = dot p (a+b) t := by
  rw [point_short,dot_fin,dot_fin,wrap,mix_short,pulses hf,pulses hf,one_mul]
  let v := a.val+b.val
  have hv : v < h+h := Nat.add_lt_add a.val_lt b.val_lt
  have vab : (a+b).val = v%h := by
    simpa only [v,Nat.cast_add,ZMod.natCast_zmod_val] using ZMod.val_natCast h v
  have eq : t=a+b ↔ t.val=v%h := by rw [← vab]; exact (ZMod.val_injective h).eq_iff.symm
  change (if v=t.val then (1:ZMod p) else 0)+(if v=t.val+h then 1 else 0)=_
  simp only [dot,eq]
  have ht := t.val_lt
  by_cases hl : v<h
  · rw [Nat.mod_eq_of_lt hl,ite_eq_right (by omega : v≠t.val+h),add_zero]
    simp only [eq_comm (a:=v)]
  · have he : v%h=v-h := by
      rw [Nat.mod_eq_sub_mod (by omega : h ≤ v),Nat.mod_eq_of_lt (by omega : v-h<h)]
    rw [he,ite_eq_right (by omega : v≠t.val),zero_add]
    simp only [show v=t.val+h ↔ t.val=v-h by omega]

theorem point_price [NeZero h] {f : Family p h} {a b : ℕ} (hf : ∀ y, Price (f y) a b)
    (y : ZMod h → ZMod p) : Price (point f y) (11*h+a) (5+b) := by
  unfold point wrap
  apply (Price.seq (wire_price _) (Price.seq (hf _) (mix_price _ _ _))).relax
  · rw [Fintype.card_fin,ZMod.card]; omega
  · omega

end Evidence.Fast
