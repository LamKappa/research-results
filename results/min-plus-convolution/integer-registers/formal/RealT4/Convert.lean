import RealT4.Select
import RealT4.APSize

namespace RealT4.AP
open RealT4.Machine

abbrev Book := ℕ × ℕ × MapN
def book (u D r : ℕ) (Q : List Ask) : Book :=
  (depth u,D,directory (depth u) r (names D Q))

def translate {Y : Type} [Fmt Y] : Code (Book × (ℕ × Y)) ℕ :=
  .seq (.gate (.pair (.pair (.fst L) (.pair (.fst R) (.snd (.snd L)))) (.lit 0)))
    Machine.Tree.fetchP

def makeX : Code (Book × Left) (Bool × Left) :=
  .bind translate (.gate (.pair (.ltn (.lit 0) R)
      (.pair (.nat .sub R (.lit 1)) (.snd (.snd L)))))

abbrev MakeQArg := (Book × Query) × ℕ
def checkBand : Gate MakeQArg Bool :=
  let j : Gate MakeQArg ℕ := .nat .add (.snd (.snd (.snd L))) (.lit 1)
  let d : Gate MakeQArg ℕ := .fst (.snd (.fst L))
  .branch (.ltn j d) (.ltn (.lit 0) (.lit 0)) (.ltn j (.nat .add d d))

def makeQ : Code (Book × Query) (Bool × Query) :=
  let d : Gate MakeQArg ℕ := .fst (.snd (.fst L))
  let q : Gate MakeQArg Query := .snd L
  .bind translate (.gate (.pair checkBand
    (.pair (.nat .sub R (.lit 1))
      (.pair q.snd.fst (.nat .sub (.nat .add q.snd.snd (.lit 1)) d)))))

variable {u K D r : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

theorem RawOK.lookup (s : RawOK u K X Y Q) (D r : ℕ)
    {A : Type} [Fmt A] {i : ℕ} (hi : i ≤ lim u) (y : A) :
    Runs (cap u) translate (book u D r Q,i,y) (plusTag r (names D Q) i) (64+depth u*100) := by
  have h := hi.trans (fits_lim u)
  rw [← directory_spec (layout u) r (names_nodup D Q) (s.keys D) h]
  apply Runs.seq (y:=((depth u,i,directory (depth u) r (names D Q)),0)) (a:=23)
    (b:=40+depth u*100)
  · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
  · exact Machine.Tree.fetchP_runs _ _ (layout u).two (layout u).depth h
  · omega

theorem RawOK.tag_height (s : RawOK u K X Y Q) (g : Band D r Q) (i : ℕ) :
    plusTag r (names D Q) i ≤ cap u := by
  unfold plusTag
  split
  · exact (label_small g.r_pos _).trans_le (s.extra g)
  · exact Nat.zero_le _

theorem RawOK.make_x (s : RawOK u K X Y Q) (g : Band D r Q) (x : Left) (hx : x ∈ X) :
    ∃ y, Runs (cap u) makeX (book u D r Q,x) (decide (x.1 ∈ names D Q),y)
      (96+depth u*100) ∧ (decide (x.1 ∈ names D Q) = true → y=codedX r (names D Q) x) := by
  let v := plusTag r (names D Q) x.1
  have hw : v ≤ cap u := s.tag_height g _
  have ht : 1 ≤ cap u := le_trans (by decide) (layout u).two
  refine ⟨(v-1,x.2),?_,?_⟩
  · apply Runs.bind (y:=v) (a:=64+depth u*100) (b:=30)
    · exact s.lookup D r (s.xf _ hx).1 x.2
    · refine .gate ?_ ?_ (by decide)
      · change (decide (0<v),(v-1,x.2)) = _
        by_cases hf : x.1 ∈ names D Q <;> simp [v,plusTag,hf]
      · simp only [Gate.safe, Gate.val,Arith.act,true_and,and_true,Nat.zero_le]
        exact ⟨ht,(Nat.sub_le _ _).trans hw⟩
    · omega
  · intro he
    simp [v,plusTag,of_decide_eq_true he,codedX]

theorem band_gate (book : Book) (q : Query) (n : ℕ) :
    checkBand.val ((book,q),n) = inBand book.2.1 q := by
  change (if decide (q.2.2+1 < book.2.1) then decide (0<0) else
    decide (q.2.2+1 < book.2.1 + book.2.1)) = _
  simp only [inBand,decide_eq_true_eq,two_mul]
  split <;> rename_i h
  · simp [not_le.mpr h]
  · simp [le_of_not_gt h]

theorem RawOK.make_q (s : RawOK u K X Y Q) (g : Band D r Q) (q : Query) (hq : q ∈ tag Q) :
    ∃ y, Runs (cap u) makeQ (book u D r Q,q) (inBand D q,y)
      (150+depth u*100) ∧ (inBand D q = true → y=codedQ D r (names D Q) q) := by
  let v := plusTag r (names D Q) q.1
  have hw : v ≤ cap u := s.tag_height g _
  have ht : 1 ≤ cap u := le_trans (by decide) (layout u).two
  have he : ∀ a, (a:ℕ) ≤ cap u → a.sub 1 ≤ cap u :=
    fun _ h => (Nat.sub_le _ _).trans h
  have h₁ : q.2.2.add 1 ≤ cap u := (s.tag_ok hq).2.2.trans_le (fits_lim _)
  have h₂ : D.add D ≤ cap u := by
    change D+D ≤ cap u
    have := g.le.trans s.ql
    have := space1 u
    omega
  have h₃ : (q.2.2.add 1).sub D ≤ cap u := (Nat.sub_le _ _).trans h₁
  refine ⟨(v-1,q.2.1,q.2.2+1-D),?_,?_⟩
  · apply Runs.bind (y:=v) (a:=64+depth u*100) (b:=84)
    · exact s.lookup D r (s.tag_ok hq).1 q.2
    · refine .gate ?_ ?_ (by decide)
      · exact Prod.ext (band_gate _ _ _) rfl
      · simp only [checkBand, Gate.safe, Gate.val, Arith.act,book,Nat.zero_le,
          ht,h₁,h₂,h₃,he _ hw,and_true,ite_self]
    · omega
  · intro ha
    simp [v,plusTag,name_active g.pos hq ha,codedQ]

def convertCost (h m : ℕ) := 45+m*(200+h*100)

theorem RawOK.x_runs (s : RawOK u K X Y Q) (g : Band D r Q) :
    Runs (cap u) (selectP makeX) (book u D r Q,X) (bandX D r Q X) (convertCost (depth u) X.length) := by
  exact (select_runs X _ (codedX r (names D Q)) (s.make_x g)).relax
    (by unfold convertCost; apply Nat.add_le_add_left; apply Nat.mul_le_mul_left;omega)

theorem RawOK.q_runs (s : RawOK u K X Y Q) (g : Band D r Q) :
    Runs (cap u) (selectP makeQ) (book u D r Q,tag Q) (bandQ D r Q)
      (convertCost (depth u) Q.length) := by
  have hv := select_runs (tag Q) (inBand D) (codedQ D r (names D Q)) (s.make_q g)
  rw [tag_length] at hv
  exact hv.relax (by unfold convertCost;apply Nat.add_le_add_left; apply Nat.mul_le_mul_left;omega)

end RealT4.AP
