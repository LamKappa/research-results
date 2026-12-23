import Candidate.MeasureReads
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

theorem staged_parameter (x B W a : Rat) :
    width (Refill.ratioStart ((1-a)^32) x (min W B/B)) ≤
      512*(width a+width x+width W+width B+1) := by
  let P := (1-a)^32
  have k := Polytope.width_pow (1-a) 32
  change width P≤_ at k
  let w := min W B/B
  obtain ⟨_,o,t,_⟩ := rat_limits
  have := width_min W B;have g := width_div (min W B) B
  change width w≤_ at g
  have := width_sub 1 a;have := width_sub 1 P;have := width_sub x (1-P)
  have := width_mul 2 (1-P);have := width_mul (2*(1-P)) w;have := width_add P (2*(1-P)*w)
  apply Nat.le_trans (width_div (x-(1-P)) (P+2*(1-P)*w))
  omega

theorem changed_size (z r W : Rat) :
    width (Refill.following z r W) ≤ 2*width z+2*width r+width W+6 := by
  obtain ⟨_,u,v,_⟩ := rat_limits
  have := width_min W r;have := width_sub 1 z;have := width_mul 2 z
  have := width_mul (1-z) r;have := width_mul (2*z) (min W r)
  apply Nat.le_trans (width_add ((1-z)*r) (2*z*min W r));omega

def stepCap : Nat := 2^120

theorem stage_arith {m t a r q w e h y p b : Nat} (m0 : 100≤m)
    (be : e≤a+7) (bw : w≤m) (bh : h≤512*(e+q+w+r+1)) (by0 : y≤2*h+2*r+w+6)
    (bp : p≤h+r) (bt : b≤t+h+r+m+1) :
    b+limb 32*(m+e+y+p)≤t+stepCap*(m+r+q+a) ∧
    limb 32*(m+e+y+p)≤stepCap*(m+r+q+a) := by
  rw [show limb 32=633825300114114700748351602688 by decide +kernel,
    show stepCap=1329227995784915872903807060280344576 by decide +kernel]
  omega

omit [DecidableEq V] in
theorem prefix_sizes {z : Refill.Tour V} (pre : Drive.Script V)
    (u : RecordedSize time M z) (a : width time+M≤width now+N ∧ M≤N) :
    RecordedSize now N ((z.1.1,pre++z.1.2.1,z.1.2.2),z.2) := by
  exact ⟨Nat.le_trans u.1 a.1,fun x m => Nat.le_trans (u.2 x m) a.2⟩

theorem Scale.stages (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    (cur : Refill.OfferOK r q a U T) (live : a≠0) (π : V → Rat) (time : Rat) :
    RecordedSize time (stepCap*(M+width r+width q+width a))
      (Refill.staged d pool o q (a/64) 32 r left π time) := by
  let W := Refill.quote d pool o left π time
  let e := a/64
  let h := Refill.ratioStart ((1-e)^32) q (min W r/r)
  let first := Refill.round d pool o left h r π time
  have s : 0≤e := by have := cur.later;unfold e;grind
  have w : e<1 := by have := cur.available;have := cur.total;unfold e;grind
  have r0 := (Refill.measured_ratio cur.base (st.measured d π time).1).1
  have ⟨p0,p1⟩ := Refill.pow_ratio s w 32
  have ⟨l,g,_⟩ := Refill.ratio_ceiling p0 p1 (cur.fits live) cur.maxQ r0
  have ⟨len,next⟩ := v.round_duration st l (Rat.le_trans g cur.maxQ) π time r
  change width first.1 ≤ width time+width h+width r+M+1 at len
  let A := Refill.following h r W
  have seq0 := v.seq_sizes next s (Rat.le_of_lt w) π 32 first.1 A (h*r)
  have t : width h≤512*(width e+width q+width W+width r+1) := staged_parameter q r W e
  have b : width A ≤ 2*width h+2*width r+width W+6 := changed_size ..
  have E : width e ≤ width a+7 :=
    Nat.le_trans (width_div a 64) (Nat.add_le_add_left rat_limits.2.2.2.1 _)
  have F : width W≤M := v.prices ..
  have ar := stage_arith v.large E F t b (width_mul h r) len
  exact prefix_sizes first.2.1 seq0 ar

end OnlineRTSP.Listing

