import Evidence.FastNet

/-! Dyadic butterflies on cyclic vectors. A vector of twice the transform
length is used for the forward pass. The inverse pass consumes the
difference of opposite coefficients, so the half-turn acts as -1. -/
namespace Evidence.Fast
open Net
variable {p h d : ℕ} [NeZero h] {A B : Type}

def wire [Fintype B] [Bank B] (f : B → A) : Net p A B :=
  .row 1 fun j _ => (f j, 1)

def mix [Fintype B] [Bank B] (f g : B → A) (c : B → ZMod p) : Net p A B :=
  .row 2 fun j i => if i.val = 0 then (f j, 1) else (g j, c j)

theorem wire_short [Fintype B] [Bank B] (f : B → A) (x : A → ZMod p) (j : B) :
    (wire f).short x j = x (f j) := by simp [wire,short,eval]

theorem mix_short [Fintype B] [Bank B] (f g : B → A) (c : B → ZMod p) (x : A → ZMod p) (j : B) :
    (mix f g c).short x j = x (f j) + c j * x (g j) := by
  simp [mix,short,eval,Fin.sum_univ_two]

abbrev Ix (d h : ℕ) := Fin (2^d) × ZMod h

def inter (i : Fin (2^d)) (b : Fin 2) : Fin (2^(d+1)) :=
  ⟨2*i.val + b.val, by rw [pow_succ]; omega⟩

def half (i : Fin (2^(d+1))) : Fin (2^d) := ⟨i.val / 2, by
  have := i.isLt.trans_eq (pow_succ 2 d)
  omega⟩

def tailBit (i : Fin (2^(d+1))) : Fin 2 := ⟨i.val % 2,by omega⟩
def lower (i : Fin (2^(d+1))) : Fin (2^d) :=
  ⟨i.val % 2^d, Nat.mod_lt _ (by positivity)⟩
def plus (i : Fin (2^d)) (b : Fin 2) : Fin (2^(d+1)) :=
  ⟨i.val + 2^d * b.val, by
    rw [pow_succ]
    rcases show b.val = 0 ∨ b.val = 1 from by omega with hb|hb <;> rw [hb] <;> simp <;> omega⟩

def fwd (p : ℕ) : (d : ℕ) → ZMod h → Net p (Ix d h) (Ix d h)
  | 0, _ => wire id
  | d+1, w =>
    .seq (wire (fun z : Fin 2 × Ix d h => (inter z.2.1 z.1,z.2.2)))
      (.seq (.copies (fun _ => fwd p d (2*w)))
        (mix (fun z => (0, lower z.1,z.2))
          (fun z => (1,lower z.1,z.2-z.1.val*w)) (fun _ => 1)))

def invStep (w : ZMod h) (b : Fin 2) (z : Ix d h) : Ix (d+1) h :=
  (plus z.1 b,z.2 + z.1.val*w)

def bwd (p : ℕ) : (d : ℕ) → ZMod h → Net p (Ix d h) (Ix d h)
  | 0, _ => wire id
  | d+1, w =>
    .seq (mix (fun z : Fin 2 × Ix d h => invStep (z.1.val*w) 0 z.2)
        (fun z => invStep (z.1.val*w) 1 z.2)
        (fun z => if z.1.val = 0 then 1 else -1))
      (.seq (.copies (fun _ => bwd p d (2*w)))
        (wire (fun z => (tailBit z.1,half z.1,z.2))))

def dot (p : ℕ) (a u : ZMod h) : ZMod p := if u=a then 1 else 0

def spike (p : ℕ) (i : ℕ) (a : ZMod h) (z : Ix d h) : ZMod p :=
  if z.1.val = i then dot p a z.2 else 0

omit [NeZero h] in
theorem split_spike (p : ℕ) (i : ℕ) (a : ZMod h) (b : Fin 2) :
    (fun v : Ix d h => spike p i a (inter v.1 b,v.2)) =
    (if b.val = i%2 then spike (d:=d) p (i/2) a else fun _ => 0) := by
  funext v
  unfold spike inter
  by_cases e : b.val=i%2
  · rw [ite_eq_left e]
    simp only [show 2*v.1.val+b.val=i ↔ v.1.val=i/2 by omega]
  · rw [ite_eq_right e,ite_eq_right (by omega : 2*v.1.val+b.val≠i)]

omit [NeZero h] in
theorem period (w : ZMod h) (hw : (2:ZMod h)^d*w = 0) (j : ℕ) :
    (↑(j%2^d) : ZMod h)*w = j*w := by
  have e := congrArg (fun z : ℕ => (z:ZMod h)*w) (Nat.mod_add_div j (2^d))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,add_mul] at e
  rw [mul_right_comm (_^d) _ w,hw,zero_mul,add_zero] at e
  exact e

theorem forward (p : ℕ) (d : ℕ) (w : ZMod h) (hw : (2:ZMod h)^d*w=0)
    (i : ℕ) (hi : i < 2^d) (a : ZMod h) (z : Ix d h) :
    (fwd p d w).short (spike p i a) z = dot p (a+(i:ZMod h)*(z.1.val:ZMod h)*w) z.2 := by
  induction d generalizing i w with
  | zero =>
    have : i = 0 := by rw [pow_zero] at hi; omega
    rw [fwd,wire_short]
    simp [spike,this]
  | succ d ih =>
    have hw' : (2:ZMod h)^d*(2*w)=0 := by rw [← mul_assoc,← pow_succ]; exact hw
    have hi' : i/2 < 2^d := by rw [pow_succ] at hi; omega
    let v := fun (b : Fin 2) (u : ZMod h) =>
      (fwd p d (2*w)).short (fun y : Ix d h => spike p i a (inter y.1 b,y.2)) (lower z.1,u)
    have splitVal (b : Fin 2) (u : ZMod h) :
        v b u = if b.val = i%2 then dot p (a + (↑(i/2:ℕ) : ZMod h)*(z.1.val:ZMod h)*(2*w)) u else 0 := by
      unfold v
      rw [split_spike]
      split
      · rw [ih _ hw' _ hi']
        simp only [lower,mul_assoc,period _ hw']
      · exact eval_zero _ _ _

    have decomp : (i:ZMod h) = 2 * ↑(i/2) + ↑(i%2) := by
      rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul,← Nat.cast_add]
      exact congrArg Nat.cast (by omega : i = 2*(i/2)+i%2)
    have e : (fwd p d (2*w)).short
        (fun t : Ix d h => spike p i a (inter t.1 (0:Fin 2),t.2)) (lower z.1,z.2)
        + 1*v 1 (z.2-z.1.val*w) = dot p (a+(i:ZMod h)*(z.1.val:ZMod h)*w) z.2 := by
      change v 0 z.2 + 1*v 1 _ = _
      rw [splitVal,splitVal,one_mul]
      rcases show i%2=0 ∨ i%2=1 from by omega with he|he
      · simp only [he,Fin.val_zero,Fin.val_one,ite_true,one_ne_zero,ite_false,add_zero]
        rw [decomp,he,Nat.cast_zero]
        congr 1
        ring
      · simp only [he,Fin.val_zero,Fin.val_one,zero_ne_one,ite_false,ite_true,zero_add]
        rw [decomp,he,Nat.cast_one]
        unfold dot
        simp only [sub_eq_iff_eq_add]
        congr 2
        ring
    simp only [fwd,short,eval,Fin.sum_univ_two,Fin.sum_univ_one,Fin.val_zero,Fin.val_one,
      ite_true,one_ne_zero,ite_false,id_eq,one_mul,wire,mix]
    rw [one_mul] at e
    exact e

def signedDot (p : ℕ) (τ a u : ZMod h) := dot p a u - dot p (a+τ) u

omit [NeZero h] in
theorem sign_half {τ : ZMod h} (hτ : τ+τ=0) (a u : ZMod h) :
    signedDot p τ (a+τ) u = -signedDot p τ a u := by
  simp [signedDot,add_assoc,hτ,neg_sub]

omit [NeZero h] in
theorem sign_move (a u τ x : ZMod h) :
    signedDot p τ (a+x) (u+x) = signedDot p τ a u := by
  simp [signedDot,dot,add_right_comm a x τ]

def wave (p : ℕ) (w τ a : ZMod h) (j : ℕ) (z : Ix d h) :=
  signedDot p τ (a+(j:ZMod h)*(z.1.val:ZMod h)*w) z.2

omit [NeZero h] in
theorem partial_wave (p : ℕ) (w τ a : ZMod h) (j : ℕ) (b : Fin 2)
    (hτ : τ+τ=0) (hw : (2:ZMod h)^d*w=τ) (z : Ix d h) :
    wave p w τ a j (invStep (b.val*w) 0 z) +
    (if b.val=0 then (1:ZMod p) else -1)*wave p w τ a j (invStep (b.val*w) 1 z) =
    if b.val=j%2 then 2*wave p (2*w) τ a (j/2) z else 0 := by
  let u := a + (j:ZMod h)*(z.1.val:ZMod h)*w
  let y := z.2 + z.1.val*(b.val*w)
  let x := a + (↑(j/2:ℕ):ZMod h)*(z.1.val:ZMod h)*(2*w)
  have ew : a+(j:ZMod h)*((z.1.val:ZMod h)+2^d)*w = u + j*τ := by
    unfold u; rw [← hw]; ring
  have ej : (j:ZMod h) = (↑(j/2:ℕ):ZMod h)*2 + ↑(j%2) := by
    have e := congrArg (fun t : ℕ => (t:ZMod h)) (show j=j/2*2+j%2 by omega)
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using e
  have et : (j:ZMod h)*τ = (↑(j%2):ZMod h)*τ := by
    rw [ej,add_mul,mul_assoc,two_mul,hτ,mul_zero,zero_add]
  change wave p w τ a j (invStep _ _ z) + _ * wave p w τ a j (invStep _ _ z) =
    if b.val=j%2 then 2*signedDot p τ x z.2 else 0
  simp only [wave,invStep,plus,Fin.val_zero,Fin.val_one,mul_zero,add_zero,mul_one,
    Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,ew,et]
  change signedDot p τ u y + (if b.val=0 then (1:ZMod p) else -1)*
    signedDot p τ (u+(↑(j%2):ZMod h)*τ) y = _
  rcases show j%2=0 ∨ j%2=1 from by omega with he|he
  · have hx : u=x := by unfold u x; rw [ej,he,Nat.cast_zero]; ring
    rcases show b.val=0 ∨ b.val=1 from by omega with hb|hb <;>
      simp [he,hb,y,hx,two_mul]
  · have hx : u=x+(z.1.val:ZMod h)*w := by unfold u x; rw [ej,he,Nat.cast_one]; ring
    rcases show b.val=0 ∨ b.val=1 from by omega with hb|hb <;>
      simp [he,hb,y,hx,two_mul,sign_half hτ,sign_move]

theorem backward (p : ℕ) (d : ℕ) (w τ a : ZMod h) (hτ : τ+τ=0)
    (hw : d ≠ 0 → (2:ZMod h)^(d-1)*w = τ)
    (i : ℕ) (hi : i < 2^d) (z : Ix d h) :
    (bwd p d w).short (wave p w τ a i) z =
      if z.1.val = i then 2^d * signedDot p τ a z.2 else 0 := by
  induction d generalizing i w with
  | zero =>
    have hz : z.1.val = 0 := by have : z.1.val < 1 := z.1.isLt; omega
    have he : i = 0 := by rw [pow_zero] at hi; omega
    rw [bwd,wire_short]
    simp [wave,he]
  | succ d ih =>
    have hw1 : (2:ZMod h)^d*w=τ := hw (Nat.succ_ne_zero _)
    have hw' : d ≠ 0 → (2:ZMod h)^(d-1)*(2*w)=τ := by
      intro hd
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d),hw1]
    have hi' : i/2 < 2^d := by rw [pow_succ] at hi; omega
    let b := tailBit z.1
    let k := (half z.1,z.2)
    let f := fun y : Ix d h =>
      wave p w τ a i (invStep (b.val*w) 0 y) +
      (if b.val=0 then (1:ZMod p) else -1)*wave p w τ a i (invStep (b.val*w) 1 y)
    have hf : f = if b.val=i%2 then (fun y : Ix d h => 2*wave p (2*w) τ a (i/2) y)
        else fun _ => 0 := by
      funext y
      rw [show f y = _ from partial_wave p w τ a i b hτ hw1 y]
      split <;> rfl
    have ex : (bwd p d (2*w)).short f k =
        if z.1.val = i then 2^(d+1) * signedDot p τ a z.2 else 0 := by
      rw [hf]
      by_cases e : b.val = i%2
      · rw [ite_eq_left e]
        change Net.eval id _ _ _ = _
        rw [Net.eval_mul]
        change 2 * (bwd p d (2*w)).short (wave p (2*w) τ a (i/2)) k = _
        rw [ih _ hw' _ hi']
        have et : k.1.val = i / 2 ↔ z.1.val=i := by
          change z.1.val%2=i%2 at e
          change z.1.val/2=i/2 ↔ _
          omega
        simp only [et,k,mul_ite,mul_zero,pow_succ',mul_assoc]
      · have hz : z.1.val ≠ i := by change z.1.val%2≠i%2 at e; omega
        rw [ite_eq_right e,ite_eq_right hz]
        exact eval_zero _ _ _
    simp only [bwd,short,eval,Fin.sum_univ_two,Fin.sum_univ_one,Fin.val_zero,Fin.val_one,
      ite_true,one_ne_zero,ite_false,id_eq,one_mul,wire,mix]
    exact ex

theorem wire_price [Fintype B] [Bank B] (f : B → A) :
    Price (p:=p) (wire f) (4*Fintype.card B) 2 := ⟨le_rfl,le_rfl⟩

theorem mix_price [Fintype B] [Bank B] (f g : B → A) (c : B → ZMod p) :
    Price (mix f g c) (7*Fintype.card B) 3 := ⟨le_rfl,le_rfl⟩

theorem fft_price (p d : ℕ) (w : ZMod h) :
    Price (fwd p d w) ((11*d+4)*2^d*h) (5*d+2) ∧
    Price (bwd p d w) ((11*d+4)*2^d*h) (5*d+2) := by
  induction d generalizing w with
  | zero =>
    simp only [fwd,bwd]
    constructor <;> apply (wire_price _).relax <;>
      simp [Ix,Fintype.card_prod,ZMod.card]
  | succ d ih =>
    obtain ⟨a,b⟩ := ih (2*w)
    constructor
    · simp only [fwd]
      apply (Price.seq (wire_price _) (Price.seq (Price.copies (fun _ => a)) (mix_price _ _ _))).relax
      · simp only [Ix,Fintype.card_prod,Fintype.card_fin,ZMod.card,pow_succ]
        exact le_of_eq (by ring)
      · omega
    · simp only [bwd]
      apply (Price.seq (mix_price _ _ _) (Price.seq (Price.copies (fun _ => b)) (wire_price _))).relax
      · simp only [Ix,Fintype.card_prod,Fintype.card_fin,ZMod.card,pow_succ]
        exact le_of_eq (by ring)
      · omega

end Evidence.Fast
