import Candidate.ReadSequence
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}

variable {offset : Rat} {m : Nat}

structure MultiBound (d : Space V) (pool vs : List V) (o : V) (left : List V)
    (r : V → Rat) (q time B offset : Rat) (n : Nat) (v : Tour V) : Prop where
  runs : Closed d o left r time v.1
  elapsed : time+(B-nextSize B q n) ≤ v.1.1
  measured : OnDates d pool o left r time offset v.1.1 v.2
  number : v.2.length=n
  debt : v.1.1-(time+(B-nextSize B q n))+gap (via d o o v.1.2.2) (nextSize B q n) ≤
    gap (via d o o left) B+pastPrice q v.2+4*n*Geo.diameter d vs

theorem cascading (h : Standing pool vs left o) (d : Space V)
    (nn : 0 ≤ q) (lim : q ≤ 1) (b : 0 ≤ B) (r : V → Rat) (time offset : Rat) (m : Nat) :
    MultiBound d pool vs o left r q time B offset m (sequence d pool o q r m left time B offset) := by
  induction m generalizing left time B offset with
  | zero =>
    simp only [sequence]
    refine ⟨⟨Drive.noOp ..,.refl _⟩,?_,by simp [OnDates],rfl,?_⟩
    · rw [next_zero];grind
    · rw [next_zero,Rat.natCast_ofNat];change _ ≤ gap (via d o o left) B+0+_;grind
  | succ m ih =>
    let x := round d pool o left q B r time
    let S := (1-q)*B
    let off := offset+q*B
    let g := sequence d pool o q r m x.2.2 x.1 S off
    let a := (offset,time,quote d pool o left r time)
    have positive := Rat.mul_nonneg nn b
    have pos : 0 ≤ S := Rat.mul_nonneg (by grind) b
    have ⟨exec,start,step⟩ := h.micro d nn lim b r time
    have work : MultiBound d pool vs o x.2.2 r q x.1 S off m g :=
      ih (exec.next h) pos x.1 off
    change MultiBound _ _ _ _ _ _ _ _ _ _ _ ((g.1.1,x.2.1++g.1.2.1,g.1.2.2),a::g.2)
    refine ⟨exec.chain work.runs,?_,?_,by rw [List.length_cons,work.number],?_⟩
    · have last := work.elapsed
      rw [next_succ];dsimp only
      change time+q*B ≤ x.1 at start
      change time+(B-nextSize S q m) ≤ g.1.1
      have e : B=q*B+S := by unfold S;grind
      grind
    · have eq : time+(off-offset) ≤ x.1 := by unfold off;exact Rat.le_trans (by grind) start
      have keep := exec.prepend eq (by unfold off;grind) work.measured
      intro z p
      rcases List.mem_cons.mp p with e|p
      · rw [e]
        have bound := Rat.le_trans exec.1.later work.runs.1.later
        exact ⟨Rat.le_refl,by dsimp only [a];grind,bound,rfl⟩
      · exact keep _ p
    · rw [next_succ,Rat.natCast_add,Rat.natCast_ofNat]
      have join : pastPrice q (a::g.2)=2*q*quote d pool o left r time+pastPrice q g.2 := rfl
      dsimp only;rw [join]
      have last := work.debt
      change x.1-(time+q*B)+gap (via d o o x.2.2) S ≤
        gap (via d o o left) B+2*q*quote d pool o left r time+4*Geo.diameter d vs at step
      change g.1.1-(time+(B-nextSize S q m))+gap (via d o o g.1.2.2) (nextSize S q m) ≤ _
      have e : B=q*B+S := by unfold S;grind
      grind
end OnlineRTSP.Refill
