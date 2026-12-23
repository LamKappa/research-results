import Candidate.DoubleTrial
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}

theorem perform_valid (h : Phase R p X G k) (st : Refill.Standing pool vs left o)
    (a : Rejected p X k G (price R X G (Refill.quote d0 pool o left π time))) (stop : k<192) :
    Tried d0 vs o left π time R p X G (price R X G (Refill.quote d0 pool o left π time))
      (segment d0 pool o π left time R p X G) := by
  let q := arcShare p X G
  let u := sliceTime R p X
  let B := unpaidMass R X G
  let W := Refill.quote d0 pool o left π time
  let M := Refill.gap (via d0 o o left) B
  let D := Geo.diameter d0 vs
  let act := Refill.fixedPlan d0 pool o left false q π time
  have ⟨nn,lim,_,bill⟩ := arc_time a stop R
  have base := Rat.mul_pos a.slice_pos h.base
  have pos : 0≤B := Rat.mul_nonneg (show 0≤X-G by have := h.bounds;grind) (Rat.le_of_lt h.base)
  have small : 0≤D := Geo.diameter_nonneg d0 vs
  have f : 0≤M := by unfold M Refill.gap;grind
  have nw : 0≤W := (st.measured d0 π time).1
  rw [segment]
  split
  · rename_i gain
    have z := st.turn d0 false nn lim π time
    have ⟨v,w,_⟩ := z.excess (st.survey π time) nn lim B
    have kept := arc_payment h a stop nw gain
    have newB : unpaidMass R X (next p X G (price R X G W))=B-u+2*q*W := by
      rw [remains];change B-stepFee R p X G W=_
      rw [kept];unfold u q;grind
    have e : 0≤(1-q)*M := Rat.mul_nonneg (by unfold q;grind) f
    change Refill.gap (via d0 o o act.1) (q*B)≤q*M+2*D at v
    change via d0 o o act.2≤(1-q)*B+2*q*W+(1-q)*M+2*D at w
    change q*B=u at bill
    rw [bill] at v
    refine ⟨Refill.play d0 o _ (z.authorized st.full),?_,?_⟩
    · dsimp only [Refill.perform,Refill.gap];grind
    · change time+u+Refill.gap (via d0 o o act.1) u-(time+u)+
        Refill.gap (via d0 o o act.2) (unpaidMass R X (next p X G (price R X G W))) ≤ M+4*D
      rw [newB];unfold Refill.gap at v ⊢;grind
  · rename_i none0
    have no : stepFee R p X G W=0 := by
      have := double_work h nw
      change ¬0<stepFee R p X G W at none0;grind
    have newB : unpaidMass R X (next p X G (price R X G W))=B := by
      rw [remains];change B-stepFee R p X G W=B
      rw [no];grind
    refine ⟨Refill.play d0 o _ (Geo.wait_legal ..),?_,?_⟩
    · dsimp only [Refill.perform,Refill.gap];grind
    · change time+u+Refill.gap (via d0 o o []) u-(time+u)+
        Refill.gap (via d0 o o left) (unpaidMass R X (next p X G (price R X G W))) ≤ M+4*D
      have v : 0≤u := Rat.le_of_lt base
      rw [newB,via_nil,d0.diag];unfold M Refill.gap;grind

theorem segment_known {π' : Y0 → Rat} (u : Drive.See π π' time) (d0 : Space Y0)
    (pool left : List Y0) (o : Y0) (R p X G : Rat) :
    segment d0 pool o π left time R p X G=segment d0 pool o π' left time R p X G := by
  simp only [segment,Refill.quoted_same u,Refill.plan_same u]

end OnlineRTSP.HeadRule

