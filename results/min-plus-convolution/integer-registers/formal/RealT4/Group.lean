import RealT4.Stages

noncomputable section
namespace RealT4.AP
open RealT4.Machine

def boot : Code GroupIn RealTree :=
  .seq (.gate (.pair (.fst L) (.snd (.snd L)))) ladderP

def reg : Code Step ℝ :=
  let sh : Gate Step Shape := .fst L
  let δ := sh.snd.snd
  .seq (.gate (.pair sh.fst (.pair (.sub δ δ) R))) hornerP

def restore : Code (GroupIn × ℝ) (List ℤ) :=
  let sh : Gate (GroupIn × ℝ) Shape := .fst L
  .seq (.gate (.pair (.pair (.nat .sub sh.fst.snd.fst (.lit 1))
    (.pair sh.fst.snd.snd sh.snd.snd)) R)) decodeP

/-- The exact six-stage program at the prepared-group interface. -/
def digitsP : Code GroupIn (List ℤ) :=
  .bind (.bind (.bind (.bind (.bind boot byColumn) byKey) byPower) reg) restore

variable {M h A D K b W : ℕ} {X : List Left} {Y : List Right} {Q : List Query}

def bootCost (h k l : ℕ) := 40+l*(125+k*10+h*160)
def regCost (h k l : ℕ) := 42+l*(125+h*100+k*10)
def readCost (b l : ℕ) := 40+200*(l+1)*(b+2)
def groupCost (h b l q y x : ℕ) :=
  bootCost h (b+1) l + layerCost h q + 1 + layerCost h y + 1 +
  layerCost h x + 1 + regCost h (b+1) l + 1 + readCost b l + 1

theorem Ready.boot_runs (s : Ready M h A D K b W X Y Q) (δ : ℝ) :
    Runs M boot (instanceIn h (b+1) A D K δ Q Y X) (steps h (b+1) δ (2*A*D*K))
      (bootCost h (b+1) (2*A*D*K)) := by
  exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 18))
    (ladder_runs δ s.two s.depth s.bsize s.span) (by unfold bootCost; omega)

theorem Ready.reg_runs (s : Ready M h A D K b W X Y Q) (δ : ℝ) (V : ℕ → ℝ) :
    Runs M reg (instanceIn h (b+1) A D K δ Q Y X,termTab h D K X V)
      (evalZ D K (b+1) X V) (regCost h (b+1) (2*A*D*K)) := by
  have hr := horner_runs X (fun x => edgeVal V (xEdge D K x)) s.two s.depth s.bsize
    s.span (s.span.trans s.full.le) (fun _ hx => s.x_pos hx)
  rw [final_suffix] at hr
  exact .seq (.gate (by simp [Gate.val,instanceIn,termTab,table])
     (by simp [Gate.safe]) (by decide : _ ≤ 29)) hr (by unfold regCost; omega)

theorem Ready.restore_runs (s : Ready M h A D K b W X Y Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs M restore (instanceIn h (b+1) A D K δ Q Y X,
      evalZ D K (b+1) X (keys Y (cols D K (b+1) δ Q)))
      ((List.range (2*A*D*K)).map (coeff D K X Y Q)) (readCost b (2*A*D*K)) := by
  have hr := s.read_program Y hδ (fun x hx => (s.xl x hx).2) (fun y hy => (s.yl y hy).2.2)
    s.dig s.span s.bsize s.radix
  refine .seq (.gate ?_ ?_ (by decide : _ ≤ 39)) hr (by unfold readCost; omega)
  · rfl
  · simp [Gate.safe, Gate.val, Arith.act,instanceIn]
    have := s.bsize
    omega

/-- One fixed program reads every digit at every location. -/
theorem Ready.digits_runs (s : Ready M h A D K b W X Y Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs M digitsP (instanceIn h (b+1) A D K δ Q Y X)
      ((List.range (2*A*D*K)).map (coeff D K X Y Q))
      (groupCost h b (2*A*D*K) Q.length Y.length X.length) := by
  have s₁ := Runs.bind (s.boot_runs δ) (s.cols_runs (b+1) δ) le_rfl
  have s₂ := Runs.bind s₁ (s.keys_runs (b+1) δ) le_rfl
  have s₃ := Runs.bind s₂ (s.terms_runs (b+1) δ) le_rfl
  have s₄ := Runs.bind s₃ (s.reg_runs δ _) le_rfl
  exact Runs.bind s₄ (s.restore_runs hδ) le_rfl

theorem Ready.at_request (s : Ready M h A D K b W X Y Q) {δ : ℝ} (hδ : 0 < δ)
    {q : Query} (hq : q ∈ Q) {u : ℕ} (hu : u < K) :
    (Machine.run digitsP (instanceIn h (b+1) A D K δ Q Y X))[whereAt D K q u]? =
       some (answer X Y q u) := by
  rw [(s.digits_runs hδ).exact]
  exact s.fetched Y hq hu

theorem groupCost_linear (h b l q y x : ℕ) :
    groupCost h b l q y x ≤ 1500 * (l+q+y+x+1)*(h+b+2) := by
  unfold groupCost bootCost layerCost scatterCost regCost readCost
  nlinarith

end RealT4.AP
