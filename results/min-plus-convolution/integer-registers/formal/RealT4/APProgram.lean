import RealT4.Gather

noncomputable section
namespace RealT4.AP
open RealT4.Machine

abbrev APIn := (ℕ × ℕ × ℝ) × List Ask × List Right × List Left

def initHeadP : Code APIn (Header × ℕ) :=
  .bind (.seq (.gate (.fst R)) lengthP) (.gate (.pair
    (.pair (.pair (.nat .add (.nat .mul (.lit 10) (.fst (.fst L))) (.lit 10))
      (.nat .add (.nat .mul (.lit 5) (.fst (.fst L))) (.lit 1))) (.snd (.fst L))) R))

def initP : Code APIn Shared :=
  .bind initHeadP
    (.bind (.seq (.gate (.pair (.fst (.fst (.fst R))) (.fst (.snd L)))) tagP)
      (.gate (.pair (.snd L) (.pair R (.snd (.snd (.fst L)))))))

def multiply : Code APIn (List (List ℤ)) :=
  .seq initP (.bind inventoryP gatherP)

def startCost (h q : ℕ) := 200+q*(225+h*260)
def totalCost (u x y q K : ℕ) := startCost (depth u) q +
  (inventoryCost u x y q K + gatherCost (depth u) K q + 1)+1

variable {u K : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

theorem raw_cells (u K : ℕ) (δ : ℝ) (Q : List Ask) (Y : List Right) (X : List Left) :
    cells ((u,K,δ),Q,Y,X) = 11 + 4*Q.length + 6*Y.length + 8*X.length := by
  simp only [cells_pair,cells_nat,cells_real,
    cells_list Q (c:=3) (by intros; simp),cells_list Y (c:=5) (by intros; simp),
    cells_list X (c:=7) (by intros; simp)]
  omega

theorem RawOK.legal (s : RawOK u K X Y Q) (δ : ℝ) :
    InputOK (cap u) ((u,K,δ),Q,Y,X) := by
  have h := s.toInput
  simp only [ok_pair,ok_real] at h ⊢
  exact ⟨⟨h.1.1,h.1.2,trivial⟩,h.2.2.2,h.2.2.1,h.2.1⟩

theorem RawOK.initHead (s : RawOK u K X Y Q) (δ : ℝ) :
    Runs (cap u) initHeadP ((u,K,δ),Q,Y,X) (header u K δ,Q.length) (75+Q.length*10) := by
  apply Runs.bind (y:=Q.length) (a:=15+Q.length*10) (b:=55)
  · apply Runs.seq (y:=Q) (a:=6) (b:=8+Q.length*10)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · exact length_runs _ (s.ql.trans (fits_lim u))
    · omega
  · refine .gate rfl ?_ (by decide)
    have hd := (layout u).depth
    unfold depth at hd
    simp only [Gate.safe,Gate.val,Arith.act,true_and,and_true]
    change ((10 ≤ cap u ∧ 10*u ≤ cap u) ∧ 10 ≤ cap u ∧ 10*u+10 ≤ cap u) ∧
      ((5 ≤ cap u ∧ 5*u ≤ cap u) ∧ 1 ≤ cap u ∧ 5*u+1 ≤ cap u)
    omega
  · omega

theorem RawOK.init (s : RawOK u K X Y Q) (δ : ℝ) :
    Runs (cap u) initP ((u,K,δ),Q,Y,X) (shared u K δ Q Y X)
      (startCost (depth u) Q.length) := by
  apply Runs.bind (y:=(header u K δ,Q.length)) (a:=75+Q.length*10)
    (b:=110+Q.length*(203+depth u*260))
  · exact s.initHead δ
  · apply Runs.bind (y:=tag Q) (a:=75+Q.length*(203+depth u*260)) (b:=28)
    · apply Runs.seq (y:=(depth u,Q)) (a:=21) (b:=50+Q.length*(203+depth u*260))
      · exact .gate rfl (by simp [Gate.safe]) (by decide)
      · exact tag_runs (layout u) Q (fun q hq => (s.qf q hq).1.trans (fits_lim u))
          (s.ql.trans (fits_lim u))
      · omega
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · omega
  · unfold startCost;nlinarith

theorem RawOK.program (s : RawOK u K X Y Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs (cap u) multiply ((u,K,δ),Q,Y,X) (outputs K X Y Q)
      (totalCost u X.length Y.length Q.length K) :=
  Runs.seq (s.init δ) (Runs.bind (s.inventory hδ) (s.gather δ) le_rfl) le_rfl

end RealT4.AP
