import RealT4.Convert

noncomputable section
namespace RealT4.AP
open RealT4.Machine

/-- A saved band contains the row dictionary and the random-access digits.
No register contains a pointer computed from a real value. -/
abbrev Saved := ℕ × MapN × Machine.Tree ℤ
abbrev Books := Machine.Tree Saved
abbrev Header := (ℕ × ℕ) × ℕ × ℝ
abbrev Shared := (Header × ℕ) × Raw
abbrev Local := Shared × ℕ
abbrev DirIn := (ℕ × Sphere.Radix) × (ℕ × List Query)
abbrev Frame := Local × Sphere.Params

def header (u K : ℕ) (δ : ℝ) : Header := ((depth u,field u),K,δ)
def shared (u K : ℕ) (δ : ℝ) (Q : List Ask) (Y : List Right) (X : List Left) : Shared :=
  ((header u K δ,Q.length),tag Q,Y,X)
def frame (u K D r : ℕ) (δ : ℝ) (Q : List Ask) (Y : List Right) (X : List Left) : Frame :=
  ((shared u K δ Q Y X,D),Sphere.params r)

def fillDir : Code DirIn MapN :=
  .seq (.bind (.seq (.gate R) namesP) (.gate (.pair (.fst L) R))) directoryP

def dirNext : Code Frame MapN :=
  let z : Gate Frame Shared := .fst L
  let head := z.fst.fst
  .seq (.gate (.pair (.pair head.fst.fst (.fst R)) (.pair (.snd L) z.snd.fst))) fillDir

def dimensionsP : Code Local Sphere.Params :=
  let h : Gate Local ℕ := .fst (.fst (.fst (.fst L)))
  let q : Gate Local ℕ := .snd (.fst L)
  .seq (.gate (.pair h (.nat .div q R))) Sphere.paramsP

variable {u K D r : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

def dirCost (h q : ℕ) := 140 + q*(230+h*290)

theorem RawOK.fill_runs (s : RawOK u K X Y Q) (g : Band D r Q) :
    Runs (cap u) fillDir ((depth u,slack r,Sphere.height r),D,tag Q)
      (directory (depth u) r (names D Q)) (dirCost (depth u) Q.length) := by
  have hl := s.ql.trans (fits_lim u)
  have hd := directory_runs (layout u) g.r_pos (g.r_le.trans hl) (s.extra g) (s.keys D) g.cap
  apply Runs.seq (y:=((depth u,slack r,Sphere.height r),names D Q)) (a:=65+Q.length*55)
    (b:=20+(names D Q).length*(170+depth u*290))
  · apply Runs.bind (y:=names D Q) (a:=48+Q.length*55) (b:=10)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2)) (names_runs D Q hl) (by omega)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · omega
  · exact hd
  · unfold dirCost
    have hx := Nat.mul_le_mul_right (170+depth u*290) (g.cap.trans g.r_le)
    nlinarith

theorem RawOK.dir_runs (s : RawOK u K X Y Q) (g : Band D r Q) (δ : ℝ) :
    Runs (cap u) dirNext (frame u K D r δ Q Y X) (directory (depth u) r (names D Q))
      (32+dirCost (depth u) Q.length) := by
  exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 31)) (s.fill_runs g) (by omega)

theorem RawOK.dimensions_runs (s : RawOK u K X Y Q) (g : Band D r Q) (δ : ℝ) :
    Runs (cap u) dimensionsP (shared u K δ Q Y X,D) (Sphere.params r) (180+depth u*115) := by
  apply Runs.seq (y:=(depth u,r)) (a:=24) (b:=150+depth u*115)
  · refine .gate ?_ ?_ (by decide)
    · change (depth u,Q.length/D) = _
      rw [g.rows]
    · simp only [Gate.safe, Gate.val,Arith.act,true_and]
      exact (Nat.div_le_self Q.length D).trans (s.ql.trans (fits_lim u))
  · exact Sphere.params_runs (layout u) g.r_pos
      (g.r_le.trans (s.ql.trans (fits_lim u))) (s.extra g)
  · omega

end RealT4.AP
