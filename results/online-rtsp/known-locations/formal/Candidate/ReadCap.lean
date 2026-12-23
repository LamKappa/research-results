import Candidate.GroupView
namespace OnlineRTSP.Geo
open Network 
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}


theorem sequence_limit (d : Space V) (pool : List V) (o : V) {q : Rat} (lo : 0≤q) (hi : q<1)
    (r : V → Rat) (n : Nat) (l : List V) (time B offset : Rat) (money : 0≤B) :
    ∀ v∈(Refill.sequence d pool o q r n l time B offset).2,
      v.1≤offset+(B-Refill.nextSize B q n) := by
  induction n generalizing l time B offset with
  | zero => intro v m;contradiction
  | succ n ih =>
    rw [Refill.sequence]
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · have h := Rat.mul_le_mul_of_nonneg_right (Refill.pow_ratio lo hi (n+1)).2 money
      change offset≤offset+(B-(1-q)^(n+1)*B)
      grind
    · have k := ih (Refill.round d pool o l q B r time).2.2 (Refill.round d pool o l q B r time).1
        ((1-q)*B) (offset+q*B) (Rat.mul_nonneg (show 0≤1-q by grind) money) _ m
      rw [Refill.next_succ];grind

theorem charge_limit {q a M omega : Rat} {vs left : List V}
    (st : Refill.Standing pool vs left u) (d : Space V)
    (cur : Refill.OfferOK B q a M omega) (r : V → Rat) (time H : Rat) :
    ∀ v∈(Refill.follow d pool u left false q a B H r time).1.2, v.1≤q*B := by
  by_cases live : a=0
  · simp [Refill.follow,Refill.run,Refill.rollOut,Refill.depart,live]
  have f : 0≤a/64 := by have := cur.later;grind
  have g : a/64<1 := by have := cur.available;have := cur.total;grind
  obtain ⟨p0,p1⟩ := Refill.pow_ratio f g 32
  let W := Refill.quote d pool u left r time
  let z := Refill.ratioStart ((1-a/64)^32) q (min W B/B)
  let A := Refill.following z B W
  let p := Refill.round d pool u left z B r time
  have ⟨_,_,nn,e,_⟩ := Refill.restore_identity cur.base (st.measured d r time).1 p0 p1
    (cur.fits live) cur.maxQ
  have eq : z*B+(A-Refill.nextSize A (a/64) 32)=q*B := e
  have k := sequence_limit d pool u f g r 32 p.2.2 p.1 A (z*B) nn
  rw [eq] at k
  simp only [Refill.follow,Bool.false_eq_true,ite_false,Refill.run,Refill.rollOut,
    Refill.depart,ite_eq_right live]
  exact k

end OnlineRTSP.Geo

