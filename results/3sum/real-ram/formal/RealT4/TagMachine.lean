import RealT4.Stream
import RealT4.Bands

namespace RealT4.AP
open RealT4.Machine
abbrev MapN := Machine.Tree ℕ

def tally (h : ℕ) : List Ask → MapN
  | [] => .empty
  | p::qs => Machine.Tree.write h p.1 (count qs p.1+1) (tally h qs)

variable {M h : ℕ}
theorem tally_lookup (c : Spec M h) (qs : List Ask) (hs : ∀ q ∈ qs, q.1 ≤ M)
    {i : ℕ} (hi : i ≤ M) :
    Machine.Tree.fetch h i (tally h qs) 0 = count qs i := by
  induction qs with
  | nil => simp [tally]
  | cons p qs ih =>
    rw [tally, count_cons, Machine.Tree.fetch_write (hi.trans_lt c.full)
      ((hs p (by simp)).trans_lt c.full), ih (fun q hq => hs q (by simp [hq]))]
    by_cases he : i=p.1 <;> simp [he,Ne.symm]

abbrev TagSt := MapN × List Query
abbrev TagStep := ℕ × Ask × TagSt

def tagState (h : ℕ) (qs : List Ask) : TagSt := (tally h qs,tag qs)
def tagStepP : Code TagStep TagSt :=
  let e : Gate TagStep Ask := .fst R
  .bind (.seq (.gate (.pair (.pair L (.pair e.fst (.fst (.snd R)))) (.lit 0)))
      Machine.Tree.fetchP)
    (.bind (.seq (.gate (.pair (.pair (.fst L) (.pair (.fst (.fst (.snd L))) (.fst (.snd (.snd L)))))
      (.nat .add R (.lit 1)))) Machine.Tree.writeP)
      (.gate (.pair R (.cons
        (.pair (.fst (.fst (.snd (.fst L)))) (.pair (.snd (.fst (.snd (.fst L)))) (.snd L)))
        (.snd (.snd (.snd (.fst L))))))))

theorem tag_step (c : Spec M h) (q : Ask) (qs : List Ask)
    (hp : q.1 ≤ M) (hs : ∀ a ∈ qs, a.1 ≤ M) (hl : qs.length < M) :
    Runs M tagStepP (h,q,tagState h qs) (tagState h (q::qs)) (185+h*260) := by
  apply Runs.bind (y:=count qs q.1) (a:=65+h*100) (b:=115+h*160)
  · apply Runs.seq (y:=((h,q.1,tally h qs),0)) (a:=24) (b:=40+h*100)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · rw [← tally_lookup c qs hs hp]
      exact Machine.Tree.fetchP_runs _ _ c.two c.depth hp
    · omega
  · apply Runs.bind (y:=tally h (q::qs)) (a:=80+h*160) (b:=32)
    · apply Runs.seq (y:=((h,q.1,tally h qs),count qs q.1+1)) (a:=29) (b:=50+h*160)
      · refine .gate rfl ?_ (by decide)
        simp only [Gate.safe, Gate.val, Arith.act, true_and, and_true]
        have := count_le qs q.1
        exact ⟨by omega,show count qs q.1+1 ≤ M by omega⟩
      · exact Machine.Tree.writeP_runs _ _ c.two c.depth hp
      · omega
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · omega
  · omega

def tagP : Code (ℕ × List Ask) (List Query) :=
  .seq (.seq (.gate (.pair L (.pair R (.pair .empty .nil)))) (foldrP tagStepP)) (.gate R)

theorem tag_runs (c : Spec M h) (qs : List Ask) (hs : ∀ q ∈ qs, q.1 ≤ M)
    (hl : qs.length ≤ M) :
    Runs M tagP (h,qs) (tag qs) (50+qs.length*(203+h*260)) := by
  have step : ∀ q rest, (q::rest).Sublist qs →
      Runs M tagStepP (h,q,tagState h rest) (tagState h (q::rest)) (185+h*260) := by
    intro q r hsub
    apply tag_step c
    · exact hs q (hsub.subset (by simp))
    · exact fun a ha => hs a (hsub.subset (by simp [ha]))
    · exact hsub.length_le.trans hl
  have hr := foldr_runs h qs (tagState h) _ step
  apply Runs.seq (y:=tagState h qs) (a:=46+qs.length*(203+h*260)) (b:=2)
  · exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 12)) hr
        (by rw [show 185+h*260+18 = 203+h*260 by omega];omega)
  · exact .gate rfl (by simp [Gate.safe]) (by decide)
  · omega

def nameStep : Code (ℕ × Query × List ℕ) (List ℕ) :=
  .gate (.branch (.eqn (.nat .add (.snd (.snd (.fst R))) (.lit 1)) L)
    (.cons (.fst (.fst R)) (.snd R)) (.snd R))

def nameList (D : ℕ) (xs : List Query) : List ℕ :=
  (xs.filter (fun t => decide (t.2.2+1=D))).map Prod.fst

def namesP : Code (ℕ × List Query) (List ℕ) :=
  .seq (.gate (.pair L (.pair R .nil))) (foldrP nameStep)

theorem names_runs (D : ℕ) (qs : List Ask) (hl : qs.length ≤ M) :
    Runs M namesP (D,tag qs) (names D qs) (45+qs.length*55) := by
  have step : ∀ q rest, (q::rest).Sublist (tag qs) →
      Runs M nameStep (D,q,nameList D rest) (nameList D (q::rest)) 37 := by
    intro q r hsub
    have hv := (slot_lt (show q ∈ tag qs from hsub.subset (by simp))).trans_le
       ((count_le _ _).trans hl)
    refine .gate ?_ ?_ (by decide)
    · change (if decide (q.2.2+1=D) then q.1 :: nameList D r else nameList D r) = _
      by_cases he : q.2.2+1 = D <;> simp [he,nameList]
    · simp only [Gate.safe,Gate.val,Arith.act,true_and,and_true,ite_self]
      exact ⟨by omega,show q.2.2+1 ≤ M from hv⟩
  have hr := foldr_runs D (tag qs) (nameList D) _ step
  rw [tag_length] at hr
  exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 12)) hr (by omega)

end RealT4.AP
