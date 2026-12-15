import Evidence.FastBlocks

namespace Evidence.Fast
open Net
variable {p h d b n : ℕ} [NeZero h] [NeZero n]

def front (p n d h b : ℕ) [NeZero n] [NeZero h] : Net p (Fin n) (Ix d h) :=
  .seq (scatter p n d h b) (fwd p d 2)

def diff (p d h : ℕ) [NeZero h] : Net p (Ix d h) (Ix d h) :=
  mix id (fun z => (z.1,z.2+↑(2^d:ℕ))) (fun _ => -1)

def middle (d : ℕ) (f : Family p h) (y : Ix d h → ZMod p) :
    Net p (Ix d h) (Ix d h) :=
  .seq (.copies fun t => point f (fun a => y (t,a))) (diff p d h)

def level (n d b : ℕ) [NeZero n] (f : Family p h) : Family p n :=
  fun y => .prep (front p n d h b) y fun cy =>
    .seq (front p n d h b) (.seq (middle d f cy)
      (.seq (bwd p d 2) (join p n d h b)))

theorem level_eq (f : Family p h) (x y : Vec p n) :
    (level n d b f y).short x =
    (join p n d h b).short ((bwd p d 2).short
      ((middle d f ((front p n d h b).short y)).short ((front p n d h b).short x))) := rfl

theorem level_comm {f : Family p h} (hf : Correct f) (x y : Vec p n) :
    (level n d b f y).short x = (level n d b f x).short y := by
  rw [level_eq,level_eq,middle,middle,short_seq,short_seq]
  congr 3
  funext t
  exact congrFun (point_comm hf (fun a => (front p n d h b).short x (t.1,a))
    (fun a => (front p n d h b).short y (t.1,a))) t.2

omit [NeZero h] [NeZero n] in
theorem half_turn (hm : h=2^d+2^d) :
    (↑(2^d:ℕ):ZMod h)+↑(2^d:ℕ)=0 := by
  rw [← Nat.cast_add,← hm,ZMod.natCast_self]

omit [NeZero n] in
theorem diff_dot (hm : h=2^d+2^d) (k : Fin (2^d) → ZMod h) (z : Ix d h) :
    (diff p d h).short (fun t => dot p (k t.1) t.2) z =
      signedDot p (↑(2^d:ℕ):ZMod h) (k z.1) z.2 := by
  have he : z.2+(↑(2^d:ℕ):ZMod h) = k z.1 ↔ z.2 = k z.1+↑(2^d:ℕ) := by
    rw [← add_left_inj (↑(2^d:ℕ):ZMod h),add_assoc,half_turn hm,add_zero]
  rw [diff,mix_short]
  simp only [id_eq,neg_one_mul,signedDot,dot,he,sub_eq_add_neg]

theorem front_pulse (hm : h=2^d+2^d) (hf : 2^d=2*b) (hn : n ≤ b*b)
    (i : Fin n) (z : Ix d h) :
    (front p n d h b).short (pulse p i) z =
      dot p ((↑(i.val%b):ZMod h)+(↑(i.val/b):ZMod h)*(z.1.val:ZMod h)*2) z.2 := by
  have hb : 0 < b := by
    have : 0 < 2^d := by positivity
    omega
  have hw : (2:ZMod h)^d*2=0 := by
    rw [mul_two]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using half_turn hm
  rw [front,short_seq,scatter_spike i hb (by omega : b ≤ h)]
  exact forward p d 2 hw _ (divide_lt hb (by omega : i.val<n+n) hn hf) _ z

theorem middle_pulse {f : Family p h} (ok : Correct f)
    (hm : h=2^d+2^d) (hf : 2^d=2*b) (hn : n ≤ b*b) (i j : Fin n) :
    (middle d f ((front p n d h b).short (pulse p j))).short
      ((front p n d h b).short (pulse p i)) =
      wave p 2 (↑(2^d:ℕ):ZMod h) (↑(i.val%b+j.val%b):ZMod h) (i.val/b+j.val/b)
        (d:=d) := by
  let k := fun (i : Fin n) (t : Fin (2^d)) =>
    (↑(i.val%b):ZMod h)+(↑(i.val/b):ZMod h)*(t.val:ZMod h)*2
  have v (l : Fin n) (t : Fin (2^d)) :
      (fun a => (front p n d h b).short (pulse p l) (t,a)) = dot p (k l t) := by
    funext a
    exact front_pulse hm hf hn l (t,a)
  have he : (copies (fun t => point f (fun a =>
      (front p n d h b).short (pulse p j) (t,a)))).short
          ((front p n d h b).short (pulse p i)) =
      (fun z : Ix d h => dot p (k i z.1 + k j z.1) z.2) := by
    funext z
    change (point f (fun a => (front p n d h b).short (pulse p j) (z.1,a))).short
      (fun a => (front p n d h b).short (pulse p i) (z.1,a)) z.2 = _
    rw [v,v,point_dot ok]
  rw [middle,short_seq,he]
  funext z
  rw [diff_dot hm (fun t => k i t+k j t),wave]
  unfold k
  rw [Nat.cast_add,Nat.cast_add]
  congr 1
  ring

theorem level_ok [Fact p.Prime] (hp : (2:ZMod p) ≠ 0)
    {f : Family p h} (ok : Correct f) (hm : h=2^d+2^d) (hf : 2^d=2*b)
    (hn : n ≤ b*b) : Correct (level n d b f) := by
  apply ext_pulses (level_comm ok)
  intro i j t
  have hb : 0 < b := by
    have : 0 < 2^d := by positivity
    omega
  have ha : i.val%b+j.val%b < 2^d := by
    have := Nat.mod_lt i.val hb
    have := Nat.mod_lt j.val hb
    omega
  have hc : i.val/b+j.val/b < 2^d := by
    have hi := (Nat.div_lt_iff_lt_mul hb).mpr (i.isLt.trans_le hn)
    have hj := (Nat.div_lt_iff_lt_mul hb).mpr (j.isLt.trans_le hn)
    omega
  have hw : d ≠ 0 → (2:ZMod h)^(d-1)*2=↑(2^d:ℕ) := by
    intro hd
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤d),Nat.cast_pow,Nat.cast_ofNat]
  have edge : (i.val/b+j.val/b)*b+(i.val%b+j.val%b) = i.val+j.val := by
    rw [Nat.add_mul,Nat.mul_comm _ b,Nat.mul_comm (j.val/b) b]
    have := Nat.div_add_mod i.val b
    have := Nat.div_add_mod j.val b
    omega
  rw [level_eq,middle_pulse ok hm hf hn]
  have he := funext (backward p d 2 (↑(2^d:ℕ):ZMod h)
    (↑(i.val%b+j.val%b):ZMod h) (half_turn hm) hw _ hc)
  rw [he]
  change (join p n d h b).short (signal p d h _ _) t = _
  rw [join_signal hp hm hf hn ha,edge]

theorem front_price (p d h b n : ℕ) [NeZero h] [NeZero n] :
    Price (front p n d h b) ((11*d+8)*2^d*h) (5*d+4) := by
  unfold front
  have a : Price (scatter p n d h b) (4*Fintype.card (Ix d h)) 2 := ⟨le_rfl,le_rfl⟩
  apply (a.seq (fft_price p d (2:ZMod h)).1).relax
  · simp only [Ix,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    exact le_of_eq (by ring)
  · omega

theorem level_price {f : Family p h} {x y : ℕ} (hf : ∀ z, Price (f z) x y)
    (a : Vec p n) :
    Price (level n d b f a) (2^d*x + (33*d+38)*2^d*h+14*n) (10*d+17+y) := by
  have fr := front_price p d h b n
  have mi (z : Ix d h → ZMod p) :
      Price (middle d f z) (2^d*(11*h+x)+7*(2^d*h)) (5+y+3) := by
    unfold middle diff
    apply (Price.seq (Price.copies (fun _ => point_price hf _)) (mix_price _ _ _)).relax
    · simp [Ix,Fintype.card_prod,ZMod.card]
    · exact le_rfl
  have jo : Price (join p n d h b) (7*Fintype.card (Fin (n+n))) 3 := ⟨le_rfl,le_rfl⟩
  have v := fr.seq ((mi ((front p n d h b).short a)).seq
    ((fft_price p d (2:ZMod h)).2.seq jo))
  constructor
  · rw [level,count]
    apply (Nat.add_le_add fr.1 v.1).trans
    rw [Fintype.card_fin]
    exact le_of_eq (by ring)
  · rw [level,span]
    exact v.2.trans (by omega)

end Evidence.Fast
