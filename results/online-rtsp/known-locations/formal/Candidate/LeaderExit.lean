import Candidate.LeaderLog
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}

theorem transfer_one (T W R b t : Rat) :
    Transfers b 0 T (max 0 (min W R-b+T)) [(b,t,W)] := by
  constructor
  · intro a e;obtain rfl := List.mem_singleton.mp e;exact Rat.le_refl
  · intro Z F h bound _
    have k := bound _ (List.mem_cons_self ..)
    dsimp only at k;grind

theorem Phase.leaving (h : Phase R p X G k) (st : Refill.Standing pool vs left o)
    (due : W=Refill.quote d0 pool o left π time)
    (selected : choose p X k G (price R X G W)=some j) :
    Leader d0 pool vs o left π time R p X G k (leaveHere left time R p X G W k j) := by
  let B := freeTime R p X k
  let Y := laterMass R X
  let C := delayed B Y
  let Q := min W (unpaidMass R X G)
  have pos : 0≤B := h.bounds.2.2.1
  have enough := clip_box (Rat.le_of_lt h.mass) pos Q
  have trim : C≤B := enough.2.1
  have cost : 0≤B-C := by grind
  have nw : 0≤W := by rw [due];exact (st.measured d0 π time).1
  have stamp := (h.observe nw).2
  obtain ⟨allowed,value⟩ := offer_selected selected
  refine ⟨fixed_visit d0 o left π time (B-C) cost,⟨enough.1,trim,enough.2.2⟩,
    Rat.le_refl,?_,?_,transfer_one C W (unpaidMass R X G) B time,?_,?_⟩
  · intro x e
    change x∈[(B,time,W)] at e
    obtain rfl := List.mem_singleton.mp e
    change B≤B ∧ time+(B-B)≤time ∧ time≤time+(B-C) ∧ W=_
    exact ⟨Rat.le_refl,by grind,by grind,due⟩
  · intro x e;change x∈[(B,time,W)] at e
    obtain rfl := List.mem_singleton.mp e;exact pos
  · intro v
    change _≤R*G+0+nextBill (locked j) Y C (balance Q B Y) v
    rw [Rat.add_zero]
    exact on_sale h.bounds.1 h.base h.window.steps.2.2.2 h.bounds.2.2.2.1 rfl rfl stamp allowed value v
  · exact stationary_cost d0 o vs left time B C (unpaidMass R X G) k

theorem advance_head (h : Phase R p X G k) (d : Rejected p X k G w) (stop : k<192)
    (t : Tried d0 vs o left π time R p X G w episode)
    (u : Leader d0 pool vs o episode.2.2 π episode.1 R p X (next p X G w) (k+1) out) :
    Leader d0 pool vs o left π time R p X G k
      (addVisit episode (increase (step p X) (X-G) w*R) out) := by
  have v := free_next R p X k
  have step0 := Rat.mul_pos d.slice_pos h.base
  have no := t.full
  unfold sliceTime at no
  have order : freeTime R p X (k+1)≤freeTime R p X k := by grind
  refine ⟨t.played.chain u.visit,
    ⟨u.funds.1,Rat.le_trans u.funds.2.1 order,u.funds.2.2⟩,?_,
    u.dated.before t.played (by grind) order,u.nonnegative,u.credit.clear order _,?_,?_⟩
  · have := u.actual;dsimp only [addVisit];grind
  · intro v0
    have j := u.promises v0
    change _≤ R*G+(increase (step p X) (X-G) w*R+earned out)+toGo out (laterMass R X) v0
    unfold next at j;grind
  · have a := u.payment
    have b := t.charged
    unfold sliceTime at b
    have p0 := remains X G p w R
    have e := edge_prev stop (Geo.diameter d0 vs)
    change out.1.1-(time+(freeTime R p X k-out.2.2.1))+via d0 o o out.1.2.2≤
      unpaidMass R X G-(increase (step p X) (X-G) w*R+earned out)+edgeCost k (Geo.diameter d0 vs)+
      Refill.gap (via d0 o o left) (unpaidMass R X G)
    grind

end OnlineRTSP.HeadRule

