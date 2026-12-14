import RealT4.Directories

noncomputable section
namespace RealT4.AP
open RealT4.Machine

abbrev Bundle := Frame × MapN
def bundle (u K D r : ℕ) (δ : ℝ) (Q : List Ask) (Y : List Right) (X : List Left) : Bundle :=
  (frame u K D r δ Q Y X,directory (depth u) r (names D Q))

def lookupBook : Gate Bundle Book :=
  let t : Gate Bundle Shared := .fst (.fst L)
  .pair t.fst.fst.fst.fst (.pair (.snd (.fst L)) R)
def toX : Code Bundle (List Left) :=
  let data : Gate Bundle Raw := .snd (.fst (.fst L))
  .seq (.gate (.pair lookupBook data.snd.snd)) (selectP makeX)
def toQ : Code Bundle (List Query) :=
  let data : Gate Bundle Raw := .snd (.fst (.fst L))
  .seq (.gate (.pair lookupBook data.fst)) (selectP makeQ)
def toShape : Gate Bundle Shape :=
  let sh : Gate Bundle Header := .fst (.fst (.fst (.fst L)))
  let A : Gate Bundle ℕ := .snd (.snd L)
  let D : Gate Bundle ℕ := .snd (.fst L)
  let K := sh.snd.fst
  let size := Gate.nat .mul (.nat .mul (.nat .add A A) D) K
  .pair (.pair sh.fst.fst (.pair (.nat .add sh.fst.snd (.lit 1)) size))
    (.pair (.pair D K) sh.snd.snd)

def toGroup : Code Bundle GroupIn :=
  .bind toX
    (.bind (.seq (.gate L) toQ)
      (.bind (.seq (.gate (.fst L)) (.gate toShape))
        (.gate (.pair R (.pair (.snd L)
          (.pair (.fst (.snd (.snd (.fst (.fst (.fst (.fst (.fst L)))))))) (.snd (.fst L))))))))

variable {u K D r : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

def prepared (u K D r : ℕ) (δ : ℝ) (Q : List Ask) (Y : List Right) (X : List Left) :=
  instanceIn (depth u) (field u+1) (Sphere.extra r) D K δ (bandQ D r Q) Y (bandX D r Q X)

theorem RawOK.to_x (s : RawOK u K X Y Q) (g : Band D r Q) (δ : ℝ) :
    Runs (cap u) toX (bundle u K D r δ Q Y X) (bandX D r Q X)
      (32+convertCost (depth u) X.length) := by
  exact .seq (.gate rfl (by simp [Gate.safe,lookupBook]) (by decide : _ ≤ 31)) (s.x_runs g)
    (by omega)

theorem RawOK.to_q (s : RawOK u K X Y Q) (g : Band D r Q) (δ : ℝ) :
    Runs (cap u) toQ (bundle u K D r δ Q Y X) (bandQ D r Q)
      (32+convertCost (depth u) Q.length) := by
  exact .seq (.gate rfl (by simp [Gate.safe,lookupBook]) (by decide : _ ≤ 31)) (s.q_runs g)
    (by omega)

theorem RawOK.shape (s : RawOK u K X Y Q) (g : Band D r Q) (δ : ℝ) :
    Runs (cap u) (.gate toShape) (bundle u K D r δ Q Y X)
      ((depth u,field u+1,2*Sphere.extra r*D*K),(D,K),δ) 120 := by
  let A := Sphere.extra r
  have ht : (A+A)*D*K ≤ cap u := by rw [← two_mul]; exact volume_cap s g
  have ha := (Nat.le_mul_of_pos_right ((A+A)*D) s.kp).trans ht
  have hd := (Nat.le_mul_of_pos_right (A+A) g.pos).trans ha
  refine .gate ?_ ?_ (by decide)
  · rw [two_mul (Sphere.extra r)]; rfl
  · simp only [toShape,Gate.safe,Gate.val,Arith.act,true_and,and_true]
    have h₁ : 1 ≤ cap u := le_trans (by decide) (layout u).two
    exact ⟨⟨h₁,field_ok u⟩,⟨hd,ha⟩,ht⟩

def prepCost (h q x : ℕ) := 270+convertCost h x+convertCost h q

theorem RawOK.assemble (s : RawOK u K X Y Q) (g : Band D r Q) (δ : ℝ) :
    Runs (cap u) toGroup (bundle u K D r δ Q Y X) (prepared u K D r δ Q Y X)
      (prepCost (depth u) Q.length X.length) := by
  apply Runs.bind (y:=bandX D r Q X) (a:=32+convertCost (depth u) X.length)
      (b:=228+convertCost (depth u) Q.length)
  · exact s.to_x g δ
  · apply Runs.bind (y:=bandQ D r Q) (a:=35+convertCost (depth u) Q.length) (b:=190)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2)) (s.to_q g δ) (by omega)
    · apply Runs.bind (y:=((depth u,field u+1,2*Sphere.extra r*D*K),(D,K),δ)) (a:=124) (b:=60)
      · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 3)) (s.shape g δ) (by omega)
      · exact .gate rfl (by simp [Gate.safe]) (by decide)
      · omega
    · omega
  · unfold prepCost;omega

end RealT4.AP
